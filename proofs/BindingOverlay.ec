(* Replay each externally requested proof hash and retain the value used by
   the simulated parties. The two tables may disagree on a logged pair. *)
require import AllCore Distr FMap FSet List.
require import MessageBinding Blinder ProofProgramming BindingGame BindingFork.
import G2 ScalarAction ScalarAction.ZModE.

op pair_of (k : query) = (k.`1,k.`2).
op aligned (overlay real : cache) (logged : (statement * tag) fset) =
  forall k, pair_of k \notin logged => overlay.[k]=real.[k].

lemma program_pair overlay real logged k c :
  aligned overlay real logged =>
  aligned overlay.[k<-c] real (logged `|` fset1 (pair_of k)).
proof. rewrite /aligned => ok j; rewrite in_fsetU in_fset1 get_setE; smt(). qed.

op reply (m : cache) (k : query) (r : exp) = odflt r m.[k].
lemma replay_pair overlay real logged k r :
  (k \in real => real.[k]=Some r) => aligned overlay real logged =>
  aligned overlay.[k<-reply overlay k r] real.[k<-r] logged.
proof.
  rewrite /aligned /reply => repeat old j fresh; rewrite !get_setE.
  smt(domE get_some).
qed.

op header_limit, blinder_limit : int.
type appkey, gauge_input.
op key_distribution : appkey distr.
module Auxiliary = {
  var keys : (target,appkey) fmap
  var gauges : (gauge_input,exp) fmap
  proc init() = { keys <- empty; gauges <- empty; }
  proc kdf(k : target) = {
    var v; if (k \notin keys) { v <$ key_distribution; keys.[k] <- v; }
    return oget keys.[k];
  }
  proc gauge(k : gauge_input) = {
    var c; if (k \notin gauges) { c <$ Uniform.dt; gauges.[k] <- c; }
    return oget gauges.[k];
  }
}.
module type SERVICES = {
  proc prepare(x : request) : (int * hdr) option
  proc finish(i : int,m : tag) : transcript option
  proc blinder(k : target) : exp option
  proc kdf(k : target) : appkey
  proc gauge(k : gauge_input) : exp
}.
module Services(I : ORA) = {
  proc prepare = I.prepare
  proc finish = I.finish
  proc blinder = I.blinder
  proc kdf = Auxiliary.kdf
  proc gauge = Auxiliary.gauge
}.
type phase = [ Begin | Answer of exp option | Finish of exp option ].
module type CALLER(S : SERVICES) = {
  proc step(action : phase) : query option * forgery
  proc save() : ForkLib.state_t {}
  proc restore(st : ForkLib.state_t) : unit {}
}.

module Phases(A : CALLER, I : ORA) = {
  proc start() = { var v; v <@ A(Services(I)).step(Begin); return v.`1; }
  proc next(c : exp option) = { var v; v <@ A(Services(I)).step(Answer c); return v.`1; }
  proc last(c : exp option) = { var v; v <@ A(Services(I)).step(Finish c); return v.`2; }
}.
(* The ordinary execution uses precisely the same resumable caller. The
   library's Q slots count repeated calls; it receives None after early exit. *)
module Direct(I : ORA) = {
  proc read(k : query option) = {
    var r; r <- None; if (k<>None) { r <@ I.hash(oget k); }
    return r;
  }
}.
module Ordinary(A : CALLER, I : ORA) = {
  proc run() = {
    var i,k,r,f;
    Auxiliary.init();
    k <@ Phases(A,I).start(); i <- 1;
    while (i<slots) {
      r <@ Direct(I).read(k);
      k <@ Phases(A,I).next(r); i <- i+1;
    }
    r <@ Direct(I).read(k);
    f <@ Phases(A,I).last(r);
    return f;
  }
}.

type budget_state = int * int * int * int * int * int * int.
type oracle_state = table * cache * (int,hdr) fmap * (int,handle_secret) fmap *
  int fset * (group * group list,int) fmap * (statement * tag) fset.
type aux_state = (target,appkey) fmap * (gauge_input,exp) fmap.
type engine_state = group * budget_state * oracle_state * (bool * bool * bool) *
  (exp * exp) * aux_state.
op encode_engine : ForkLib.state_t * query option * engine_state -> ForkLib.state_t.
op decode_engine : ForkLib.state_t -> ForkLib.state_t * query option * engine_state.
axiom engine_roundtrip : cancel encode_engine decode_engine.

module Engine = {
  proc save() : engine_state = {
    return (E.challenge,(E.b,E.n,E.q,E.used,E.external,E.queries,E.finishes),
      (E.seen,E.hashes,E.archive,E.secrets,E.closed,E.headers,E.pairs),
      (E.hit,E.clash,E.monitor),(Header.saved_u,Header.saved_rho),
      (Auxiliary.keys,Auxiliary.gauges));
  }
  proc restore(st : engine_state) = {
    E.challenge <- st.`1;
    (E.b,E.n,E.q,E.used,E.external,E.queries,E.finishes) <- st.`2;
    (E.seen,E.hashes,E.archive,E.secrets,E.closed,E.headers,E.pairs) <- st.`3;
    (E.hit,E.clash,E.monitor) <- st.`4;
    (Header.saved_u,Header.saved_rho) <- st.`5;
    (Auxiliary.keys,Auxiliary.gauges) <- st.`6;
  }
  proc answer(slot : query option,r : exp) = {
    var k,out; k <- oget slot; out <- None;
    if (slot<>None) {
      if (k \notin E.hashes /\ E.queries<E.q) {
        E.hashes.[k] <- r; E.queries <- E.queries+1;
      }
      out <- E.hashes.[k];
    }
    return out;
  }
}.
module Overlay(A : CALLER) = {
  module U = A(Services(E))
  var pending : query option
  proc start(dpub : group) = {
    E.init(true,dpub,(header_limit,blinder_limit,slots));
    Auxiliary.init();
    pending <@ Phases(A,E).start(); return pending;
  }
  proc next(r : exp) = {
    var c; c <@ Engine.answer(pending,r);
    pending <@ Phases(A,E).next(c); return pending;
  }
  proc last(r : exp) = {
    var c,f,i,h,out;
    c <@ Engine.answer(pending,r); f <@ Phases(A,E).last(c);
    i <- oget E.headers.[anchor f.`1]; h <- oget E.archive.[i];
    out <- None;
    if (!E.hit /\ !E.clash /\ anchor f.`1 \in E.headers /\ (f.`1,f.`2) \notin E.pairs) {
      out <- Some (f,(h.`1.`2*first_exp,(oget E.secrets.[i]).`1));
    }
    return out;
  }
  proc save() = {
    var a,s; a <@ U.save(); s <@ Engine.save();
    return encode_engine (a,pending,s);
  }
  proc restore(st : ForkLib.state_t) = {
    var a,s; (a,pending,s) <- decode_engine st;
    Engine.restore(s); U.restore(a);
  }
}.

lemma fresh_agreement overlay real logged (f : forgery) :
  aligned overlay real logged => (f.`1,f.`2) \notin logged =>
  overlay.[checked_input f] = real.[checked_input f].
proof. by move=> ok fresh; apply ok. qed.

lemma finish_preserves (real : cache) :
  hoare[E.finish : aligned E.hashes real E.pairs ==> aligned E.hashes real E.pairs].
proof.
  proc; sp 1; if; last by auto.
  inline Sim.prove; auto; progress; apply program_pair.
  assumption.
qed.

op well_formed (dpub : group) (n : int) (ix : (group * group list,int) fmap)
    (hs : (int,hdr) fmap) (us : (int,handle_secret) fmap) =
  forall id, id \in ix =>
    let i=oget ix.[id] in let h=oget hs.[i] in let a=h.`1.`2*first_exp in
    i<=n /\ anchor (stmt h)=id /\ a<>zero /\
    (stmt h).`1=embedded_coordinate dpub (oget us.[i]).`1 a.

lemma insert_header dpub n ix hs us (h : hdr) (u : handle_secret) :
  well_formed dpub n ix hs us =>
  h.`1.`2*first_exp<>zero =>
  (stmt h).`1=embedded_coordinate dpub u.`1 (h.`1.`2*first_exp) =>
  well_formed dpub (n+1) ix.[anchor (stmt h)<-n+1] hs.[n+1<-h] us.[n+1<-u].
proof.
  move=> old ha pt id; rewrite mem_set !get_setE.
  have [eqid|other] : id=anchor (stmt h) \/ id<>anchor (stmt h) by smt().
  + by rewrite eqid /= !get_set_sameE /=.
  move=> present; have prior : id \in ix by smt().
  have := old id prior; smt(get_setE).
qed.

lemma draw_provenance dpub0 x0 :
  hoare[EmbedDraw.draw : dpub=dpub0 /\ xs=coeff x0 ==>
    res.`1<>None => let v=oget res.`1 in
      v.`2<>zero /\ head e v.`3=embedded_coordinate dpub0 res.`2 (v.`2*first_exp)].
proof.
  proc; inline Header.embedded; auto; progress;
    smt(omit_supp).
qed.

lemma prepare_provenance :
  hoare[E.prepare :
    first_exp<>zero /\ well_formed E.challenge E.used E.headers E.archive E.secrets
    ==> well_formed E.challenge E.used E.headers E.archive E.secrets].
proof.
  proc; sp 1; if; last by auto.
  exists* E.challenge,x; elim* => dpub0 req.
  seq 2 : (x=req /\ E.challenge=dpub0 /\ first_exp<>zero /\
    well_formed E.challenge (E.used-1) E.headers E.archive E.secrets /\
    (v<>None => let data=oget v in data.`2<>zero /\
       head e data.`3=embedded_coordinate dpub0 secret (data.`2*first_exp))).
  + call (draw_provenance dpub0 req); auto; smt().
  if; auto; progress; smt(insert_header F.mulf_eq0).
qed.

op covers (overlay real : cache) =
  forall k, k \in real => k \in overlay.

module Checked(A : CALLER) = {
  proc run(dpub : group) = {
    var f,final_input;
    E.init(true,dpub,(header_limit,blinder_limit,slots));
    f <@ Ordinary(A,E).run();
    final_input <- checked_input f;
    return !E.hit /\ !E.clash /\ anchor f.`1 \in E.headers /\
      (f.`1,f.`2) \notin E.pairs /\ final_input \in E.hashes /\ verifies f (oget E.hashes.[final_input]);
  }
}.
module Guess(A : CALLER) = {
  proc run(dpub : group) = {
    var f,k,w;
    E.init(true,dpub,(header_limit,blinder_limit,slots)); f <@ Ordinary(A,E).run();
    k <- checked_input f; w <@ E.test(f);
    return (w /\ !E.hit /\ !E.clash,k \in E.hashes);
  }
}.
section Bridge.
declare module A <: CALLER{-O,-Header,-Auxiliary,-Input,-KeyOnlyFork,-Overlay,-ForkLib.LRO}.

lemma final_guess dpub &m :
  Pr[Game(EmbedDraw,Sim,Ordinary(A)).main(true,dpub,(header_limit,blinder_limit,slots))
     @ &m : res /\ !E.hit /\ !E.clash] <=
  Pr[Checked(A).run(dpub) @ &m : res]+1%r/G2.order%r.
proof.
  have -> : Pr[Game(EmbedDraw,Sim,Ordinary(A)).main(true,dpub,(header_limit,blinder_limit,slots))
     @ &m : res /\ !E.hit /\ !E.clash] = Pr[Guess(A).run(dpub) @ &m : res.`1].
  + byequiv (: ={glob A,glob E,glob Auxiliary} /\ guard{1} /\ ={dpub} /\ limits{1}=(header_limit,blinder_limit,slots) ==> (res{1} /\ !E.hit{1} /\ !E.clash{1})=res{2}.`1) => //.
    + proc; wp; call (_ : ={arg,glob E} ==> ={res,glob E}); first by sim.
      wp; call (_ : ={glob A,glob E,glob Auxiliary} ==> ={res,glob E}); first by sim.
      by inline *; auto; smt().
    smt().
  rewrite Pr[mu_split res.`2].
  have checked : Pr[Guess(A).run(dpub) @ &m : res.`1 /\ res.`2] <=
     Pr[Checked(A).run(dpub) @ &m : res].
  + byequiv (: ={arg,glob E,glob A,glob Auxiliary} ==> res{1}.`1 /\ res{1}.`2 => res{2}) => //.
    + proc; seq 2 2 : (={f,glob E}); first by sim.
      by inline E.test; auto; smt(Uniform.dt_ll).
  have miss : Pr[Guess(A).run(dpub) @ &m : res.`1 /\ !res.`2] <= 1%r/G2.order%r.
  + byphoare (_ : true ==> _) => //; proc.
    seq 3 : (k=checked_input f) 1%r (1%r/G2.order%r) 0%r 0%r => //.
    + inline E.test; wp; rnd (pred1 (claimed f.`3)); wp; skip; progress;
        smt(Uniform.dt1E).
    + by hoare; wp; conseq (_ : true ==> true); auto.
  by smt().
qed.
end section Bridge.

module Forward = {
  var observed : cache
  proc read(k : query option) = {
    var r,c; r <@ ForkLib.LRO.get(k);
    observed <- record observed k r;
    c <@ Engine.answer(k,r); return c;
  }
}.

op consistent (overlay observed : cache) logged oracle =
  aligned overlay observed logged /\ covers overlay observed /\ agrees observed oracle.
lemma forward_update overlay observed logged oracle slot r :
  consistent overlay observed logged oracle =>
  let newro=if slot \in oracle then oracle else oracle.[slot<-r] in
  let v=oget newro.[slot] in
  let k=oget slot in
  let newtab=if slot<>None /\ k \notin overlay then overlay.[k<-v] else overlay in
  consistent newtab (record observed slot v) logged newro.
proof.
  move=> [al [cov agr]] /=; split; last split; last exact (agrees_get observed oracle slot r agr).
  + case: slot => [|k] /=; first by rewrite /record.
    rewrite /record /=.
    pose v := oget (if Some k \in oracle then oracle else oracle.[Some k<-r]).[Some k].
    have same : k \in observed => observed.[k]=Some v by smt(get_some domE get_set_sameE).
    have h := replay_pair overlay observed logged k v same al.
    case: (k \in overlay) => inc /=.
    + by move: h; rewrite /reply (get_some _ _ inc) /= set_get.
    have absent : overlay.[k]=None by smt(domE).
    by move: h; rewrite /reply absent /=.
  case: slot => [|k] /=; first exact cov.
  rewrite /record /covers /=; smt(mem_set).
qed.

lemma read_coupled (before : int) :
  equiv[Direct(E).read ~ Forward.read :
    ={arg,glob E} /\ E.queries{1}=before /\ before<E.q{1} /\
    consistent E.hashes{2} Forward.observed{2} E.pairs{2} ForkLib.LRO.m{2}
    ==> ={res,glob E} /\ E.queries{2}<=before+1 /\
    consistent E.hashes{2} Forward.observed{2} E.pairs{2} ForkLib.LRO.m{2}].
proof.
  proc; inline E.hash ForkLib.LRO.get Engine.answer; sp.
  case (k{1}=None).
  + rcondf{1} 1; first by auto.
    wp; rnd{2}; skip; progress; smt(forward_update Uniform.dt_ll).
  rcondt{1} 1; first by auto.
  sp; if{1}.
  + wp; rnd; skip; progress;
      smt(forward_update domE get_set_sameE).
  wp; rnd{2}; skip; progress; smt(forward_update Uniform.dt_ll).
qed.
