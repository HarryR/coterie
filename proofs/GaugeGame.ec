
(* Adaptive false-statement game for a reach equation or a false position.
   shape_of selects a fixed relation and its first messages from the hash input.
   For a malformed main proof one may select any all-false position as a
   function of that input, before the challenge is sampled. *)
require import AllCore Distr FMap FSet StdOrder.
require import MessageBinding LinearSigma GaugeBound.
import ScalarAction ScalarAction.ZModE.

type relation = linmap * point * point.
type shape = [ One of relation | Three of relation & relation & relation ].
type key.
op shape_of : key -> shape.
op outside (r : relation) = linear r.`1 /\ !(exists w, r.`1 w=r.`2).
op bad_shape (s : shape) = with s = One r => outside r
                        with s = Three a b d => outside a /\ outside b /\ outside d.
op bad (k : key) = bad_shape (shape_of k).
type answer = (exp * exp * exp) * (vec * vec * vec).
op accepts_shape (s : shape) (c : exp) (z : answer) =
  with s = One r => accepts r.`1 r.`2 r.`3 c z.`2.`1
  with s = Three a b d => total z.`1=c /\
    accepts a.`1 a.`2 a.`3 z.`1.`1 z.`2.`1 /\
    accepts b.`1 b.`2 b.`3 z.`1.`2 z.`2.`2 /\
    accepts d.`1 d.`2 d.`3 z.`1.`3 z.`2.`3.

op accepts_key (k : key) = accepts_shape (shape_of k).

op unique_for (k : key) (p : exp option) =
  forall c z, accepts_key k c z => Some c=p.
op prediction (k : key) = choiceb (unique_for k) None.
lemma predicts k : bad k => unique_for k (prediction k).
proof.
  move=> outside_k; rewrite /prediction; apply (choicebP (unique_for k) None).
  move: outside_k; rewrite /bad /unique_for /accepts_key.
  case: (shape_of k) => [r|a b d] /=.
  + move=> [lin no_witness]; have [p spec] := false_linear_candidate _ _ r.`3 lin no_witness.
    exists p => c z verified; rewrite -(spec c); by exists z.`2.`1.
  move=> [[la oa] [[lb ob] [ld od]]].
  have [p spec] := false_position_candidate _ _ _ _ _ _ a.`3 b.`3 d.`3 la lb ld oa ob od.
  exists p => c z [shares [ac [bc dc]]]; rewrite -(spec c).
  exists z.`1; rewrite shares /=; split; first by exists z.`2.`1.
  split; [by exists z.`2.`2 | by exists z.`2.`3].
qed.

module type HASH = {proc get(k : key) : exp option}.
module type ADV_HASH(HH : HASH) = {proc run() : key * answer}.
module Hash(T : TRIAL) = {
  var tab : (key,exp) fmap
  var used,limit : int
  proc get(k : key) = {
    var o; if (k \notin tab /\ used<limit) {
      o <@ T.fresh(prediction k);
      if (o<>None) { tab.[k] <- oget o; used <- used+1; }
    }
    return tab.[k];
  }
}.
module Independent = {
  proc fresh(unused : exp option) = { var c; c <$ Uniform.dt; return Some c; }
}.
module Params = {var q : int}.
module Game(A : ADV_HASH,T : TRIAL) = {
  proc run() = {
    var f,c;
    Hash.tab <- empty; Hash.used <- 0; Hash.limit <- Params.q;
    f <@ A(Hash(T)).run();
    Hash.limit <- Hash.limit+1;
    c <@ Hash(T).get(f.`1);
    return c<>None /\ bad f.`1 /\ accepts_key f.`1 (oget c) f.`2;
  }
}.
module Track(A : ADV_HASH,T : TRIAL) = {
  proc run() = { var win; win <@ Game(A,T).run(); }
}.
op marked (m : (key,exp) fmap) (hit : bool) =
  forall k, k \in m => bad k => m.[k]=prediction k => hit.
lemma mark_new m hit k c :
  marked m hit => marked m.[k<-c] (hit \/ Some c=prediction k).
proof. rewrite /marked => old j; rewrite mem_set get_setE; smt(). qed.

lemma marked_win (m : (key,exp) fmap) hit k z :
  marked m hit => m.[k]<>None => bad k => accepts_key k (oget m.[k]) z => hit.
proof.
  move=> old present outside verified; have member : k \in m by smt(domE).
  apply (old k member outside); rewrite (get_some _ _ member).
  exact (predicts k outside (oget m.[k]) z verified).
qed.

lemma coupled_get (lim : int) (key0 : key) :
  equiv[Hash(Independent).get ~ Hash(H).get :
    k{2}=key0 /\ ={k,Hash.tab,Hash.used,Hash.limit} /\ Hash.used{2}=H.count{2} /\
    Hash.limit{2}<=lim /\ H.limit{2}=lim /\ marked Hash.tab{2} H.hit{2}
    ==> res{2}=Hash.tab{2}.[key0] /\ ={res,Hash.tab,Hash.used,Hash.limit} /\ Hash.used{2}=H.count{2} /\
    Hash.limit{2}<=lim /\ H.limit{2}=lim /\ marked Hash.tab{2} H.hit{2}].
proof.
  proc; if; [by auto; smt() | | by auto; smt()].
  inline Independent.fresh H.fresh; sp; rcondt{2} 1; first by auto; smt().
  sp; wp; rnd; skip; progress; smt(mark_new).
qed.

section Adaptive.
declare module A <: ADV_HASH{-Hash,-H,-Params}.
lemma adaptive_gauge_bound q &m : Params.q{m}=q => 0<=q =>
  Pr[Game(A,Independent).run() @ &m : res] <= (q+1)%r/G2.order%r.
proof.
  move=> budget pos.
  have trial := fresh_trials (Track(A)) q &m pos.
  apply (RealOrder.ler_trans _ _ _ _ trial).
  byequiv (: ={glob A,Params.q} /\ Params.q{1}=q /\ arg{2}=q ==> res{1} => H.hit{2}) => //.
  proc; inline Track(A,H).run Game(A,H).run.
  seq 4 7 : (={f,Hash.tab,Hash.used,Hash.limit} /\ Hash.used{2}=H.count{2} /\
    Hash.limit{2}=q /\ H.limit{2}=q+1 /\ marked Hash.tab{2} H.hit{2}).
  + call (_ : ={Hash.tab,Hash.used,Hash.limit} /\ Hash.used{2}=H.count{2} /\
      Hash.limit{2}=q /\ H.limit{2}=q+1 /\ marked Hash.tab{2} H.hit{2}).
    + proc*; exists* k{2}; elim* => input.
      call (coupled_get (q+1) input); by auto; smt().
    by auto; smt(mem_empty).
  exists* f{2}; elim* => forged; wp; call (coupled_get (q+1) forged.`1).
  by auto; progress; smt(marked_win).
qed.
end section Adaptive.
