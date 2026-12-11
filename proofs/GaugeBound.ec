(* One fresh challenge per distinct input and a last, previously unqueried
   verification. Cache hits are replays of an earlier trial. The caller may
   choose the unique possible accepting challenge, even if it cannot compute it. *)
require import AllCore Distr StdBigop StdRing List FelTactic.
require import MessageBinding LinearSigma.
import ScalarAction Bigreal.
module type TRIAL = { proc fresh(candidate : exp option) : exp option }.
module type CALLER(H : TRIAL) = { proc run() : unit }.
module H = {
  var count,limit : int
  var hit : bool
  proc fresh(candidate : exp option) = {
    var c,out; out <- None;
    if (count < limit) {
      count <- count+1; c <$ Uniform.dt; out <- Some c;
      hit <- hit \/ out=candidate;
    }
    return out;
  }
}.
module Trials(A : CALLER) = {
  proc main(q : int) = {
    H.limit <- q+1; H.count <- 0; H.hit <- false; A(H).run();
  }
}.
section Bound.
declare module A <: CALLER{-H}.
lemma fresh_trials q &m : 0<=q =>
  Pr[Trials(A).main(q) @ &m : H.hit] <= (q+1)%r / G2.order%r.
proof.
  move=> hq.
  fel 3 H.count (fun _ => 1%r/G2.order%r) (q+1) H.hit
    [H.fresh : (H.count < H.limit)] (H.limit=q+1 /\ 0<=H.count<=q+1).
  + rewrite BRA.sumr_const count_predT size_range RField.intmulr; smt().
  + smt().
  + by auto; smt().
  + proc; rcondt 2; first by auto.
    sp; wp; rnd (pred1 (oget candidate)); skip; progress; smt(Uniform.dt1E).
  + by move=> c; proc; sp 1; if; auto; smt().
  by move=> bad c; proc; rcondf 2; auto; smt().
qed.
end section Bound.

lemma candidate_for (accept : exp -> bool) :
  (forall c d, accept c => accept d => c=d) =>
  exists (predicted : exp option), forall c, accept c <=> Some c=predicted.
proof.
  move=> unique; case: (exists c, accept c) => [[d hd]|none].
  + exists (Some d); smt().
  exists None; smt().
qed.


lemma false_linear_candidate f y r : linear f => !(exists w, f w=y) =>
  exists (p : exp option), forall c, possible f y r c <=> Some c=p.
proof.
  move=> lin outside; apply candidate_for; smt(false_unique).
qed.

op root_possible f1 f2 f3 y1 y2 y3 r1 r2 r3 c =
  exists (s : exp * exp * exp), total s=c /\
    possible f1 y1 r1 s.`1 /\ possible f2 y2 r2 s.`2 /\ possible f3 y3 r3 s.`3.

lemma false_position_candidate f1 f2 f3 y1 y2 y3 r1 r2 r3 :
  linear f1 => linear f2 => linear f3 =>
  !(exists w, f1 w=y1) => !(exists w, f2 w=y2) => !(exists w, f3 w=y3) =>
  exists (p : exp option), forall c,
    root_possible f1 f2 f3 y1 y2 y3 r1 r2 r3 c <=> Some c=p.
proof.
  move=> l1 l2 l3 o1 o2 o3; apply candidate_for => c d [s [<- hs]] [t [<- ht]].
  apply (three_false_unique f1 f2 f3 y1 y2 y3 r1 r2 r3); smt().
qed.
