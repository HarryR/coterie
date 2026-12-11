(* The outer game has no proof simulator. An embedded header is represented
   by its nonzero base exponent and offset, which the reduction retains. *)
require import AllCore Distr List FMap FSet.
require import MessageBinding ProofProgramming BindingGame.
require ForkingRO.
import G2 ScalarAction ScalarAction.ZModE.

type opening = exp * exp. (* blinded base exponent, saved offset *)
type submission = (forgery * opening) option.
type evidence = exp * exp * exp. (* base exponent, offset, response *)
const slots : { int | 1 <= slots } as slots_pos.

clone ForkingRO as ForkLib with
  type query_t <- query option, type resp_t <- exp,
  type in_t <- group, type aux_t <- evidence,
  op dresp <- Uniform.dt, op Q <- slots
proof Q_pos, dresp_ll, dresp_uni.
realize Q_pos by exact slots_pos.
realize dresp_ll by exact Uniform.dt_ll.
realize dresp_uni by move=> x y _ _; rewrite !Uniform.dt1E.

(* A bounded caller pauses before each external proof-hash call. None is a
   padding slot. It can retain the result of an early termination privately. *)
module type CLIENT = {
  proc start(dpub : group) : query option
  proc next(c : exp) : query option
  proc last(c : exp) : submission
  proc save() : ForkLib.state_t
  proc restore(s : ForkLib.state_t) : unit
}.

op receipt (dpub : group) (k : query) (c : exp) (v : evidence) =
  v.`1<>zero /\ k.`1.`2=g^v.`1 /\ k.`1.`1=embedded_coordinate dpub v.`2 v.`1 /\
  accepts_anchor k.`1.`2 k.`1.`1 k.`3 c v.`3.

lemma accepted_receipt dpub (f : forgery) a u c :
  a<>zero => f.`1.`2=g^a => f.`1.`1=embedded_coordinate dpub u a =>
  verifies f c => receipt dpub (checked_input f) c (a,u,response f.`3).
proof.
  rewrite /verifies /receipt /checked_input /accepts_anchor /=.
  by move=> ha base ct [_ ->]; rewrite -mulcA mulVc mulc1.
qed.

lemma extract_receipts dpub k c1 c2 v1 v2 :
  receipt dpub k c1 v1 => receipt dpub k c2 v2 => c1<>c2 =>
  g ^ (recover c1 c2 v1.`3 v2.`3 v1.`2) = dpub.
proof.
  move=> [ha [base [ct first]]] [_ [_ [_ second]]] ne.
  apply (fork_recovers_challenge dpub k.`3 v1.`1 v1.`2);
    smt().
qed.

type registers = group * query option * (query,exp) fmap.
op pack : registers -> ForkLib.state_t.
op unpack : ForkLib.state_t -> registers.
axiom registers_roundtrip : cancel pack unpack.

op record (m : cache) (o : query option) (c : exp) =
  if o=None then m else m.[oget o <- c].
op verdict (dpub : group) (m : cache) (sub : submission)
    : (query option) option * evidence =
  let (f,opn)=oget sub in let (a,u)=opn in
  let k=checked_input f in
  let out=(a,u,response f.`3) in
  (if sub<>None /\ k \in m /\ checks f /\ claimed f.`3=oget m.[k] /\
      receipt dpub k (oget m.[k]) out then Some (Some k) else None,out).

module KeyOnlyFork(A : CLIENT) = {
  var regs : registers
  proc init(dpub : group) = {
    var k; k <@ A.start(dpub); regs <- (dpub,k,empty); return k;
  }
  proc continue(c : exp) = {
    var k,m;
    m <- record regs.`3 regs.`2 c;
    k <@ A.next(c); regs <- (regs.`1,k,m); return k;
  }
  proc finish(c : exp) = {
    var sub,m;
    m <- record regs.`3 regs.`2 c;
    sub <@ A.last(c);
    return verdict regs.`1 m sub;
  }
  proc getState() = {
    var st; st <@ A.save(); return ForkLib.pair_st (pack regs,st);
  }
  proc setState(st : ForkLib.state_t) = {
    var p; p <- ForkLib.unpair_st st; regs <- unpack p.`1; A.restore(p.`2);
  }
}.
module Input = {
  var dpub : group
  proc gen() = { return dpub; }
}.
op branch_ok (dpub : group) (result : (query option) option * evidence)
    (m : (query option,exp) fmap) =
  exists k, result.`1=Some (Some k) /\ Some k \in m /\
    receipt dpub k (oget m.[Some k]) result.`2.
op agrees (m : cache) (oracle : (query option,exp) fmap) =
  forall k, m.[k]=oracle.[Some k].

lemma scalar_collision : ForkLib.ForkingLRO.pr_collision = 1%r/G2.order%r.
proof.
  have mass := mu1_uni_ll _ zero ForkLib.dresp_uni Uniform.dt_ll.
  rewrite Uniform.dt1E Uniform.dt_fu /= in mass. by rewrite /ForkLib.ForkingLRO.pr_collision -mass.
qed.

lemma agrees_get m oracle slot r : agrees m oracle =>
  let next=if slot \in oracle then oracle else oracle.[slot <- r] in
  agrees (record m slot (oget next.[slot])) next.
proof.
  rewrite /agrees /record => old; case slot => [|k] /=.
  + case: (None \in oracle) => /= _ j; by rewrite ?get_setE /= old.
  case: (Some k \in oracle) => present /= j; rewrite !get_setE /=;
    smt(get_some).
qed.

lemma verdict_ok dpub m sub oracle : agrees m oracle =>
  ForkLib.success_ro oracle (verdict dpub m sub).`1 =>
  branch_ok dpub (verdict dpub m sub) oracle.
proof.
  move=> corr; rewrite /verdict /ForkLib.success_ro /branch_ok /=.
  case: (oget sub) => f [a u] /=.
  pose good := sub<>None /\ checked_input f \in m /\ checks f /\ claimed f.`3=oget m.[checked_input f] /\ receipt dpub (checked_input f) (oget m.[checked_input f]) (a,u,response f.`3).
  have [yes|no] : good \/ !good by smt().
  + rewrite yes /= => ext; exists (checked_input f); rewrite -(corr (checked_input f)); smt().
  by rewrite no.

qed.

module Solve(A : CLIENT) = {
  proc run() = {
    var k,left,right,c1,c2;
    (k,left,right) <@ ForkLib.IForkerRO(Input,KeyOnlyFork(A)).run();
    c1 <- oget ForkLib.IForkerRO.m1.[oget k];
    c2 <- oget ForkLib.IForkerRO.m2.[oget k];
    return recover c1 c2 left.`3 right.`3 left.`2;
  }
}.

section KeyOnly.
declare module A <: CLIENT{-KeyOnlyFork,-Input,-ForkLib.Red,-ForkLib.ForkingLRO.FRO,
  -ForkLib.LRO,-ForkLib.ForkingLRO.Log,-ForkLib.ForkingLRO.ForkStopping.Runner,
  -ForkLib.ForkingLRO.IForker,-ForkLib.IForkerRO}.
declare axiom start_ll : islossless A.start.
declare axiom next_ll : islossless A.next.
declare axiom last_ll : islossless A.last.
declare axiom client_rewind :
  exists (enc : glob A -> ForkLib.state_t), injective enc /\
  (forall &m, Pr[A.save() @ &m : (glob A)=(glob A){m} /\ res=enc (glob A){m}]=1%r) /\
  (forall &m s (x : glob A), s=enc x => Pr[A.restore(s) @ &m : glob A=x]=1%r) /\
  islossless A.restore.

lemma core_rewind :
  exists (enc : glob KeyOnlyFork(A) -> ForkLib.state_t), injective enc /\
  (forall &m, Pr[KeyOnlyFork(A).getState() @ &m : (glob KeyOnlyFork(A))=(glob KeyOnlyFork(A)){m} /\
     res=enc (glob KeyOnlyFork(A)){m}]=1%r) /\
  (forall &m s (x : glob KeyOnlyFork(A)), s=enc x =>
     Pr[KeyOnlyFork(A).setState(s) @ &m : glob KeyOnlyFork(A)=x]=1%r) /\
  islossless KeyOnlyFork(A).setState.
proof.
  elim client_rewind => enc [inj [save [restore ll]]].
  exists (fun (x : glob KeyOnlyFork(A)) => ForkLib.pair_st (pack x.`2,enc x.`1)).
  split; first by smt(ForkLib.pair_st_inj registers_roundtrip).
  split.
  + move=> &m; byphoare (_ : glob KeyOnlyFork(A)=(glob KeyOnlyFork(A)){m} ==> _) => //.
    proc; call (: (glob A)=(glob A){m} ==> (glob A)=(glob A){m} /\ res=enc (glob A){m}).
    + bypr => &h eq; rewrite -eq; apply save.
    by auto.
  split; last by proc; islossless.
  move=> &m s x ->; byphoare (_ : arg=ForkLib.pair_st (pack x.`2,enc x.`1) ==> _) => //.
  proc; call (: arg=enc x.`1 ==> (glob A)=x.`1).
  + bypr => &h ->; by apply restore.
  by auto; smt(ForkLib.pair_st_can registers_roundtrip).
qed.

lemma real_get m slot :
  hoare[ForkLib.LRO.get : x=slot /\ agrees m ForkLib.LRO.m ==>
    agrees (record m slot res) ForkLib.LRO.m].
proof.
  proc; auto; progress; smt(agrees_get).
qed.

lemma key_only_valid :
  hoare[ForkLib.ForkStoppingRO.IRunnerRO(Input,KeyOnlyFork(A),ForkLib.LRO).run :
    ForkLib.LRO.m=empty ==>
    ForkLib.success_ro ForkLib.LRO.m res.`1 =>
      branch_ok Input.dpub res ForkLib.LRO.m].
proof.
  proc; inline ForkLib.ForkStoppingRO.RunnerRO Input.gen.
  seq 5 : (KeyOnlyFork.regs.`1=Input.dpub /\ q=KeyOnlyFork.regs.`2 /\
           agrees KeyOnlyFork.regs.`3 ForkLib.LRO.m).
  + while (KeyOnlyFork.regs.`1=Input.dpub /\ q=KeyOnlyFork.regs.`2 /\
           agrees KeyOnlyFork.regs.`3 ForkLib.LRO.m).
    + exists* KeyOnlyFork.regs; elim* => saved.
      inline KeyOnlyFork(A).continue; wp; call (_ : true); wp.
      call (real_get saved.`3 saved.`2); auto; smt().
    inline KeyOnlyFork(A).init; wp; call (_ : true); auto; smt(emptyE).
  exists* KeyOnlyFork.regs; elim* => saved.
  inline KeyOnlyFork(A).finish; wp; call (_ : true); wp.
  call (real_get saved.`3 saved.`2); auto; smt(verdict_ok).

qed.

module Trial(C : CLIENT) = {
  proc run() = {
    var o; ForkLib.LRO.init();
    o <@ ForkLib.ForkStoppingRO.IRunnerRO(Input,KeyOnlyFork(C),ForkLib.LRO).run();
    return ForkLib.success_ro ForkLib.LRO.m o.`1;
  }
}.

lemma key_only_fork p &m :
  Pr[Trial(A).run() @ &m : res]=p =>
  p^2/slots%r-p*ForkLib.ForkingLRO.pr_collision <=
    Pr[Solve(A).run() @ &m : g^res=Input.dpub{m}].
proof.
  move=> probability.
  byphoare (_ : (glob KeyOnlyFork(A))=(glob KeyOnlyFork(A)){m} /\
                  Input.dpub=Input.dpub{m} ==> _) => //.
  proc; wp.
  call (ForkLib.forking_lemma_ro Input (KeyOnlyFork(A)) core_rewind _ _ _ _
    (fun (s : glob Input * glob KeyOnlyFork(A)) =>
       s.`1=Input.dpub{m} /\ s.`2=(glob KeyOnlyFork(A)){m})
    (fun (v : glob Input * ((query option) option * evidence) * (query option,exp) fmap) =>
       branch_ok v.`1 v.`2 v.`3) _ p _).
  + by proc.
  + by proc; islossless; exact start_ll.
  + by proc; islossless; exact next_ll.
  + by proc; islossless; exact last_ll.
  + conseq key_only_valid; smt().
  + bypr => &h [init emptyro]; rewrite -probability.
    byequiv (: ={glob A,Input.dpub,KeyOnlyFork.regs} /\ ForkLib.LRO.m{1}=empty
        ==> res{2}=ForkLib.success_ro ForkLib.LRO.m{1} res{1}.`1) => //.
    proc*; inline Trial(A).run ForkLib.LRO.init.
    by wp; call (_ : ={glob A,Input.dpub,KeyOnlyFork.regs,ForkLib.LRO.m}
                  ==> ={res,ForkLib.LRO.m}); [sim | auto].
    by move: init => />; smt().
  skip; rewrite /= /branch_ok; progress.
  move: H; case: result => o v1 v2 /= [_ [hm [hn [ne [[k [same [hk ac1]]] [j [other [hj ac2]]]]]]]].
  subst o.
  have eqk : k=j by smt().
  subst j.
  apply (extract_receipts Input.dpub{m} k _ _ v1 v2) => //.
  move: ne => /=; rewrite (get_some m1 _ hk) (get_some m2 _ hj); smt().

qed.
lemma key_only_bound &m :
  let p=Pr[Trial(A).run() @ &m : res] in p^2/slots%r-p/G2.order%r <=
    Pr[Solve(A).run() @ &m : g^res=Input.dpub{m}].
proof. have h := key_only_fork _ &m (eq_refl _); by move: h; rewrite scalar_collision /=. qed.
end section KeyOnly.
