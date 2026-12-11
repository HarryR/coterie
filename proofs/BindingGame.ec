(* The adversary chooses a request and can interleave preparations, finishes
   and hash queries. A handle keeps its header and secret after finishing.
   The honest prover keeps z and the private witness material for that handle.
   The simulator needs only the public header and tag. The embedded experiment counts a win only if neither table was hit. *)
require import AllCore Distr FMap FSet List StdOrder StdBigop StdRing FelTactic.
require import MessageBinding Blinder ProofProgramming.
import G2 ScalarAction ScalarAction.ZModE Bigreal.

require FreshSimulation.

type request, aux, witness_material, transcript.
type handle_secret = exp * witness_material.
type pub = target * exp * group list.
type hdr = pub * aux * request.
type forgery = statement * tag * transcript.
op tau : exp.
op first_exp : exp.
op remaining_coeff : request -> exp list.
op coeff (x : request) = first_exp :: remaining_coeff x.
op material : request -> pub -> (aux * witness_material) distr.
op other_anchor : hdr -> group list.
op public_fields : hdr -> fields.
op stmt (h : hdr) : statement =
  (head e h.`1.`3, g ^ (h.`1.`2 * first_exp), other_anchor h, public_fields h).
op anchor (s : statement) = (s.`1,s.`2 :: s.`3).
op claimed : transcript -> exp.
op response : transcript -> exp.
op other_input : forgery -> rest.
op checked_input (f : forgery) : query =
  (f.`1, f.`2, f.`1.`2 ^ (response f.`3) / f.`1.`1 ^ (claimed f.`3), other_input f).
op checks : forgery -> bool.
op verifies (f : forgery) (c : exp) = checks f /\ c=claimed f.`3.
op simcoins : hdr -> tag -> (exp -> exp -> rest * transcript) distr.

clone FreshSimulation.FreshFS as MainFS with
  type key <- query, type answer <- transcript, type context <- hdr * tag.

(* Each tape fixes the first messages and a response function before the
   challenge is drawn. Only the challenger holds the tape. *)
type commitment_tape = (group * rest) * (exp -> transcript).
op commit : hdr -> handle_secret -> tag -> commitment_tape distr.
op honest_tapes (h : hdr) (secret : handle_secret) (m : tag) =
  dmap (commit h secret m) (fun (t : commitment_tape) =>
    ((stmt h,m,t.`1.`1,t.`1.`2),t.`2)).

module type PROVER = {
  proc prove(h : hdr, secret : handle_secret, m : tag, seen : cache) : query * exp * transcript
}.
module Sim = {
  proc prove(h : hdr, unused : handle_secret, m : tag, seen : cache) = {
    var f, c, z, k;
    f <$ simcoins h m;
    c <$ Uniform.dt;
    z <$ Uniform.dt;
    k <- input (stmt h) m (g ^ (h.`1.`2 * first_exp))
               ((anchor (stmt h)).`1) c (fun r => (f c r).`1) z;
    return (k,c,(f c z).`2);
  }
}.

type sample = target * exp * group list * table.
module type PREP = {
  proc draw(dpub : group, t : exp, xs : exp list, seen : table) : sample option * exp
}.
module RealDraw = {
  proc draw(dpub : group, t : exp, xs : exp list, seen : table) = {
    var r;
    r <@ Header.real(t,xs,seen);
    return (Some r,Header.honest_z);
  }
}.
module EmbedDraw = {
  proc draw(dpub : group, t : exp, xs : exp list, seen : table) = {
    var r;
    r <@ Header.embedded(dpub,t,xs,seen);
    return (r,Header.saved_u);
  }
}.

module type ORA = {
  proc blinder(k : target) : exp option
  proc hash(k : query) : exp option
  proc prepare(x : request) : (int * hdr) option
  proc finish(i : int, m : tag) : transcript option
}.
module type ADV(O : ORA) = {proc run() : forgery}.

module O(Draw : PREP, P : PROVER) = {
  var challenge : group
  var b,n,q, used, external, queries, finishes : int
  var seen : table
  var hashes : cache
  var archive : (int,hdr) fmap
  var secrets : (int,handle_secret) fmap
  var closed : int fset
  var headers : (group * group list,int) fmap
  var pairs : (statement * tag) fset
  var hit, clash, monitor : bool

  proc init(guard : bool, dpub : group, limits : int * int * int) = {
    monitor <- guard; challenge <- dpub;
    (b,n,q) <- limits;
    used <- 0; external <- 0; queries <- 0; finishes <- 0;
    seen <- empty; hashes <- empty; archive <- empty; secrets <- empty;
    closed <- fset0; headers <- empty; pairs <- fset0; hit <- false; clash <- false;
  }
  proc blinder(k : target) = {
    var r;
    if (k \notin seen /\ external < n) {
      r <$ omit zero; seen <- seen.[k <- r]; external <- external+1;
    }
    return seen.[k];
  }
  proc hash(k : query) = {
    var c;
    if (k \notin hashes /\ queries < q) {
      c <$ Uniform.dt; hashes <- hashes.[k <- c]; queries <- queries+1;
    }
    return hashes.[k];
  }
  proc prepare(x : request) = {
    var out, v, data, secret, rawkey, rho, coords, extra, h;
    out <- None;
    if (used < b /\ !hit) {
      used <- used+1;
      (v,secret) <@ Draw.draw(challenge,tau,coeff x,seen);
      if (v = None) { hit <- true; }
      else {
        (rawkey,rho,coords) <- ((oget v).`1,(oget v).`2,(oget v).`3);
        data <- (rawkey,rho,coords);
        extra <$ material x data;
        h <- (data,extra.`1,x);
        seen <- seen.[rawkey <- rho]; headers <- headers.[anchor (stmt h) <- used];
        archive <- archive.[used <- h]; secrets <- secrets.[used <- (secret,extra.`2)];
        out <- Some (used,h);
      }
    }
    return out;
  }
  proc finish(i : int, m : tag) = {
    var out, h, secret, k, c, p;
    out <- None;
    if (i \in archive /\ i \notin closed /\ finishes < b /\ !clash /\ (oget archive.[i]).`1.`2 <> zero) {
      h <- oget archive.[i]; secret <- oget secrets.[i];
      closed <- closed `|` fset1 i; finishes <- finishes+1;
      (k,c,p) <@ P.prove(h,secret,m,hashes);
      clash <- clash \/ (monitor /\ k \in hashes);
      hashes <- hashes.[k <- c];
      pairs <- pairs `|` fset1 (stmt h,m);
      out <- Some p;
    }
    return out;
  }
  proc test(f : forgery) = {
    var k,c;
    k <- checked_input f;
    c <$ Uniform.dt;
    if (k \in hashes) { c <- oget hashes.[k]; }
    return anchor f.`1 \in headers /\ (f.`1,f.`2) \notin pairs /\ verifies f c;
  }
}.
module Game(Draw : PREP, P : PROVER, A : ADV) = {
  module Or = O(Draw,P)
  proc main(guard : bool, dpub : group, limits : int * int * int) = {
    var f, win;
    Or.init(guard,dpub,limits);
    f <@ A(Or).run();
    win <@ Or.test(f);
    return win;
  }
}.

module E = O(EmbedDraw,Sim).

lemma embedded_abort (d t : exp) xs seen &m : t <> zero =>
  Pr[Header.embedded(g^d,t,xs,seen) @ &m : res = None] <=
  (card (fdom seen))%r * (1%r/(G2.order-1)%r).
proof.
  move=> ht.
  have <- : Pr[Header.honest(t,xs,seen) @ &m : res = None] =
            Pr[Header.embedded(g^d,t,xs,seen) @ &m : res = None]
    by byequiv (joint_header d).
  exact (honest_abort t xs seen &m ht).
qed.

lemma sim_clash (h0 : hdr) m0 seen0 s0 &m :
  first_exp <> zero => h0.`1.`2 <> zero =>
  Pr[Sim.prove(h0,s0,m0,seen0) @ &m : res.`1 \in seen0] <=
  (card (fdom seen0))%r * (1%r/G2.order%r).
proof.
  move=> ha hr; byphoare (_ : h=h0 /\ seen=seen0 ==> _) => //.
  proc; wp; rnd (fun z => input (stmt h) m (g ^ (h.`1.`2 * first_exp))
    ((anchor (stmt h)).`1) c (fun r => (f c r).`1) z \in seen0).
  rnd; rnd; skip; progress.
  + by apply program_hit; smt(F.mulf_eq0).
qed.

section Bounds.
declare module A <: ADV{-O,-Header}.
lemma blinder_loss (d : exp) b n q &m : tau <> zero => 0<=b => 0<=n =>
  Pr[Game(EmbedDraw,Sim,A).main(true,g^d,(b,n,q)) @ &m : E.hit] <=
  b%r*((n+b)%r/(G2.order-1)%r).
proof.
  move=> ht hb hn.
  fel 1 E.used (fun _ => (n+b)%r/(G2.order-1)%r) b E.hit
    [O(EmbedDraw,Sim).prepare : (E.used < E.b /\ !E.hit); O(EmbedDraw,Sim).finish : false;
     O(EmbedDraw,Sim).blinder : false; O(EmbedDraw,Sim).hash : false; O(EmbedDraw,Sim).test : false]
    (E.b=b /\ E.n=n /\ E.challenge=g^d /\ 0<=E.used<=b /\
     0<=E.external<=n /\ card (fdom E.seen) <= E.external+E.used).
  + rewrite BRA.sumr_const count_predT size_range RField.intmulr; smt().
  + smt().
  + inline E.init; auto; smt(fdom0 fcards0).
  + by proc; if; auto; smt().
  + by move=> c; proc; if; auto; smt().
  + by move=> bad c; proc; if; auto; smt(fdom_set fcardU1 mem_fdom).
  + proc; rcondt 2; first by auto.
    sp; seq 1 : (v=None) ((n+b)%r/(G2.order-1)%r) 1%r _ 0%r (!E.hit) => //.
    + by call (_ : !E.hit ==> !E.hit); first by proc; inline *; auto.
    + inline EmbedDraw.draw; wp; sp.
      call (: tau<>zero /\ challenge=g^d /\ card (fdom seen)<=n+b ==> res=None).
      + bypr => &h [ht' [-> hcard]].
        apply (RealOrder.ler_trans _ _ _ (embedded_abort _ _ _ _ &h ht')).
        apply RealOrder.ler_wpmul2r; smt(order_gt1 RealOrder.invr_ge0).
      by auto; smt().
    + rcondf 1; first by auto. by hoare; auto.
  + move=> c; proc; rcondt 2; first by auto.
    seq 3 : (c < E.used /\ E.b=b /\ E.n=n /\ E.challenge=g^d /\ 0<=E.used<=b /\ 0<=E.external<=n /\ card (fdom E.seen) < E.external+E.used).
    + by inline *; auto; smt().
    by if; auto; smt(fdom_set fcardU1 mem_fdom).
  move=> bad c; proc; rcondf 2; auto; smt().
qed.

lemma proof_loss (d : exp) b n q &m : first_exp<>zero => 0<=b => 0<=q =>
  Pr[Game(EmbedDraw,Sim,A).main(true,g^d,(b,n,q)) @ &m : E.clash] <=
  b%r*((q+b)%r/G2.order%r).
proof.
  move=> ha hb hq.
  fel 1 E.finishes (fun _ => (q+b)%r/G2.order%r) b E.clash
    [O(EmbedDraw,Sim).finish : (i \in E.archive /\ i \notin E.closed /\ E.finishes<E.b /\ !E.clash /\
                                 (oget E.archive.[i]).`1.`2<>zero);
     O(EmbedDraw,Sim).hash : false; O(EmbedDraw,Sim).prepare : false;
     O(EmbedDraw,Sim).blinder : false; O(EmbedDraw,Sim).test : false]
    (E.b=b /\ E.q=q /\ 0<=E.finishes<=b /\ 0<=E.queries<=q /\
      card (fdom E.hashes)<=E.queries+E.finishes).
  + rewrite BRA.sumr_const count_predT size_range RField.intmulr; smt().
  + smt().
  + inline E.init; auto; smt(fdom0 fcards0).

  + proc; rcondt 2; first by auto.
    wp; exists* E.hashes; elim* => tab; sp; call (: seen=tab /\ h.`1.`2<>zero /\ card (fdom seen)<=q+b ==> res.`1 \in tab).
    + bypr => &h [<- [hr hc]].
      apply (RealOrder.ler_trans _ _ _ (sim_clash _ _ _ _ &h ha hr)).
      apply RealOrder.ler_wpmul2r; smt(order_gt1 RealOrder.invr_ge0).
    by auto; smt().
  + move=> c; proc; rcondt 2; first by auto.
    inline Sim.prove; auto; smt(fdom_set fcardU1 mem_fdom).
  + move=> bad c; proc; rcondf 2; auto; smt().
  + by proc; if; auto; smt().
  + by move=> c; proc; if; auto; smt().
  by move=> bad c; proc; if; auto; smt(fdom_set fcardU1 mem_fdom).
qed.
end section Bounds.


op honest_data (t : exp) xs (p : pub) z =
  z<>zero /\ p.`1=raw t z /\ p.`2<>zero /\ p.`3=real_coords z xs.
op honest_handle (h : hdr) (s : handle_secret) =
  honest_data tau (coeff h.`3) h.`1 s.`1 /\
  (h.`2,s.`2) \in material h.`3 h.`1.
op related (d : exp) (h : hdr) (s u : handle_secret) =
  honest_handle h s /\ s.`1=h.`1.`2*(d+u.`1).

lemma draw_good (d t0 : exp) xs0 tab :
  equiv [RealDraw.draw ~ EmbedDraw.draw :
    ={t,xs,seen} /\ t{1}=t0 /\ xs{1}=xs0 /\ seen{1}=tab /\ dpub{2}=g^d ==>
    res{2}.`1<>None =>
    res{1}.`1=res{2}.`1 /\
    let r=oget res{1}.`1 in
    honest_data t0 xs0 (r.`1,r.`2,r.`3) res{1}.`2 /\
    res{1}.`2=r.`2*(d+res{2}.`2)].
proof.
  proc; inline Header.real Header.embedded; wp; sp.
  swap{1} 3 -2; wp.
  rnd (fun z => z/rho{1}-d) (fun u => rho{1}*(d+u)).
  rnd; skip; progress; move/omit_supp: H => hr;
    try (by move: H7; rewrite raw_embed cancel_scale // H6).
  + by rewrite cancel_offset.
  + rewrite offsetsE omit_supp in H2.
    rewrite offsetsE !omit1; smt(F.mulf_eq0 F.addr_eq0 F.opprK).
  + by rewrite offsetsE omit_supp; apply offset_valid; smt(omit_supp).
  + by rewrite cancel_scale.
  + by rewrite raw_embed coords_embed cancel_scale // H6.
  + smt(omit_supp).
qed.

op handles d (p : (int,hdr) fmap) (zs us : (int,handle_secret) fmap) =
  forall i, i \in p => related d (oget p.[i]) (oget zs.[i]) (oget us.[i]).
lemma handles_set d p zs us i h z u :
  handles d p zs us => related d h z u =>
  handles d p.[i<-h] zs.[i<-z] us.[i<-u].
proof.
  move=> old fresh j; rewrite mem_set !get_setE.
  case: (j=i) => /=; smt().
qed.

module Honest = {
  proc prove(h : hdr, secret : handle_secret, m : tag, seen : cache) = {
    var result;
    result <@ MainFS.FS.real(honest_tapes h secret m,seen);
    return result;
  }
}.
module SimFixed = {
  proc view(ctx : hdr * tag, c : exp) = {
    var h,m,f,z,k;
    (h,m) <- ctx; f <$ simcoins h m; z <$ Uniform.dt;
    k <- input (stmt h) m (g ^ (h.`1.`2 * first_exp))
      ((anchor (stmt h)).`1) c (fun r => (f c r).`1) z;
    return (k,(f c z).`2);
  }
}.

(* Finishing an honest handle can only insert a fresh value or write back
   the value already in the table. *)
lemma honest_cached (tab : cache) :
  hoare[Honest.prove : seen=tab ==> res.`1 \in tab => tab.[res.`1]=Some res.`2].
proof.
  proc; inline MainFS.FS.real; wp.
  seq 3 : (seen0=tab); first by auto.
  if; auto; smt(get_some).
qed.
module R = O(RealDraw,Honest).
section Composition.
declare module A <: ADV{-O,-Header}.
declare axiom material_ll : forall x data, is_lossless (material x data).
declare axiom commit_ll : forall h s m, is_lossless (commit h s m).
declare axiom sim_ll : forall h m, is_lossless (simcoins h m).
declare axiom adv_ll : forall (I <: ORA{-A}), islossless I.blinder =>
  islossless I.hash => islossless I.prepare => islossless I.finish => islossless A(I).run.
declare axiom fixed_sim (h0 : hdr) (s0 : handle_secret) (m0 : tag) :
  honest_handle h0 s0 =>
  equiv[MainFS.Fixed.real ~ SimFixed.view :
    coins{1}=honest_tapes h0 s0 m0 /\ ctx{2}=(h0,m0) /\ ={c} ==> ={res}].

lemma fresh_sim (h0 : hdr) (s0 : handle_secret) (m0 : tag) (tab : cache) :
  equiv[Honest.prove ~ Sim.prove :
    h{1}=h0 /\ secret{1}=s0 /\ m{1}=m0 /\ ={h,m,seen} /\ seen{1}=tab /\ honest_handle h0 s0
    ==> res{2}.`1 \notin tab => ={res}].
proof.
  have [valid|invalid] : honest_handle h0 s0 \/ !honest_handle h0 s0 by smt().
  + transitivity MainFS.Program(SimFixed).simulate
      (h{1}=h0 /\ secret{1}=s0 /\ m{1}=m0 /\ seen{1}=tab /\ ctx{2}=(h0,m0)
        ==> res{2}.`1 \notin tab => ={res})
      (ctx{1}=(h{2},m{2}) ==> ={res}) => //.
    + smt().
    + proc*; inline Honest.prove; wp.
      call (MainFS.fs_fresh SimFixed (honest_tapes h0 s0 m0) (h0,m0) tab (fixed_sim h0 s0 m0 valid)); auto.
    proc; inline SimFixed.view; swap{2} 2 -1; wp; rnd; wp; rnd; wp; rnd; auto.
  by exfalso; smt().
qed.

lemma prepare_match (d : exp) :
  equiv[R.prepare ~ E.prepare :
    ={x,O.used,O.b,O.seen,O.archive,O.headers} /\ !O.hit{1} /\ !O.hit{2} /\
    O.challenge{2}=g^d /\ handles d O.archive{1} O.secrets{1} O.secrets{2}
    ==> !O.hit{2} => !O.hit{1} /\ ={res,O.used,O.seen,O.archive,O.headers} /\
        handles d O.archive{1} O.secrets{1} O.secrets{2}].
proof.
  proc; sp 1 1; if; [by smt() | | by auto; smt()].
  exists* O.seen{1}, x{1}; elim* => tab req.
  seq 2 2 : (={O.used,O.archive,O.seen,O.headers,x} /\
    !O.hit{1} /\ !O.hit{2} /\ handles d O.archive{1} O.secrets{1} O.secrets{2} /\
    (v{2}<>None => v{1}=v{2} /\
      let r=oget v{1} in honest_data tau (coeff x{1}) (r.`1,r.`2,r.`3) secret{1} /\
      secret{1}=r.`2*(d+secret{2}))).
  + call (draw_good d tau (coeff req) tab); auto.
  if{2}.
  + if{1}; auto; smt(material_ll).
  rcondf{1} 1; first by auto; smt().
  wp; rnd; wp; skip; progress; have [eqv [hd hz]] := H2 H3; rewrite ?eqv //.
  + by rewrite -eqv.
  apply handles_set => //; rewrite /related; smt().
qed.

lemma finish_match (d : exp) :
  equiv[R.finish ~ E.finish :
    ={i,m,O.archive,O.closed,O.b,O.finishes,O.pairs,O.hashes} /\ !O.clash{1} /\ !O.clash{2} /\
    !O.monitor{1} /\ O.monitor{2} /\ handles d O.archive{1} O.secrets{1} O.secrets{2}
    ==> !O.clash{2} => !O.clash{1} /\ ={res,O.archive,O.closed,O.finishes,O.pairs,O.hashes} /\
        handles d O.archive{1} O.secrets{1} O.secrets{2}].
proof.
  proc; sp 1 1; if; [by smt() | | by auto; smt()].
  exists* O.hashes{2},(oget O.archive.[i]){1},(oget O.secrets.[i]){1},m{1};
    elim* => tab h0 s0 m0.
  wp; call (fresh_sim h0 s0 m0 tab); auto; progress; smt().
qed.


local lemma offsets_ll (x : group) : is_lossless (offsets x).
proof. by rewrite -{1}(ScalarAction.expgK x) offsetsE omit_ll. qed.

local lemma embed_prepare_ll : islossless E.prepare.
proof. proc; inline *; islossless; smt(material_ll omit_ll offsets_ll). qed.

lemma run_good (d : exp) :
  equiv[Game(RealDraw,Honest,A).main ~ Game(EmbedDraw,Sim,A).main :
    ={glob A,limits} /\ ={dpub} /\ !guard{1} /\ guard{2} /\ dpub{2}=g^d
    ==> !E.hit{2} /\ !E.clash{2} => ={res}].
proof.
  proc.
  seq 2 2 : ((!E.hit{2} /\ !E.clash{2}) => ={f,O.headers,O.pairs,O.hashes}).
  + call (: (E.hit \/ E.clash),
    ={O.challenge,O.b,O.n,O.q,O.used,O.external,O.queries,O.finishes,O.seen,O.hashes,O.archive,O.closed,O.headers,O.pairs} /\
    !O.monitor{1} /\ O.monitor{2} /\ !O.hit{1} /\ !O.clash{1} /\ O.challenge{2}=g^d /\
    handles d O.archive{1} O.secrets{1} O.secrets{2}, true) => //.

    + exact adv_ll.
    + by proc; if; auto; smt().
    + move=> /> &2 hbad; proc; if; auto; smt(omit_ll).
    + move=> />; proc; if; auto; smt(omit_ll).
    + by proc; if; auto; smt().
    + by move=> /> &2 hbad; proc; if; auto; smt(Uniform.dt_ll).
    + by move=> />; proc; if; auto; smt(Uniform.dt_ll).
    + by proc*; call (prepare_match d); auto; smt().
    + move=> /> &2 hbad; proc; inline *; islossless;
        smt(material_ll omit_ll).
    + move=> />; conseq embed_prepare_ll (: E.hit \/ E.clash ==> E.hit \/ E.clash) => //.
      proc; sp 1; if; last by auto.
      seq 2 : E.clash; first by inline *; auto; smt().
      by if; auto; smt().
    + by proc*; call (finish_match d); auto; smt().
    + move=> /> &2 hbad; proc; inline *; islossless; smt(commit_ll dmap_ll Uniform.dt_ll).
    + move=> />; proc; sp 1; if; inline *; auto; smt(sim_ll Uniform.dt_ll).
    by inline *; auto; rewrite /handles; smt(mem_empty).
  by inline *; wp; rnd; wp; skip; smt().
qed.

lemma binding_before_fork (d : exp) b n q &m :
  tau<>zero => first_exp<>zero => 0<=b => 0<=n => 0<=q =>
  Pr[Game(RealDraw,Honest,A).main(false,g^d,(b,n,q)) @ &m : res] <=
  Pr[Game(EmbedDraw,Sim,A).main(true,g^d,(b,n,q)) @ &m : res /\ !E.hit /\ !E.clash]
    + b%r*((n+b)%r/(G2.order-1)%r) + b%r*((q+b)%r/G2.order%r).
proof.
  move=> ht ha hb hn hq.
  have cover : Pr[Game(RealDraw,Honest,A).main(false,g^d,(b,n,q)) @ &m : res] <=
    Pr[Game(EmbedDraw,Sim,A).main(true,g^d,(b,n,q)) @ &m :
       (res /\ !E.hit /\ !E.clash) \/ (E.hit \/ E.clash)]
    by byequiv (run_good d) => //; smt().
  have h1 := blinder_loss A d b n q &m ht hb hn.
  have h2 := proof_loss A d b n q &m ha hb hq.
  move: cover; rewrite Pr[mu_or] Pr[mu_or]; smt(ge0_mu).
qed.
end section Composition.


(* Verification spends no extra adversarial query slot. Count its independent
   guess at a previously unevaluated input separately. *)
lemma unqueried_verify (f0 : forgery) &m :
  checked_input f0 \notin E.hashes{m} =>
  Pr[E.test(f0) @ &m : res] <= 1%r/G2.order%r.
proof.
  move=> miss; byphoare (_ : f=f0 /\ checked_input f \notin E.hashes ==> _) => //.
  proc; rcondf 3; first by auto.
  wp; rnd (pred1 (claimed f0.`3)); wp; skip; progress; smt(Uniform.dt1E).
qed.
