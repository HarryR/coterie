(* Algebra used by the honest-header embedding and the final extraction in
   "Binding a message to an honest broadcast". Group notation is multiplicative. *)
require import AllCore.
require Group.

clone Group.CyclicGroup as G2.
axiom prime_order : IntDiv.prime G2.order.
clone G2.PowZMod as ScalarAction with lemma prime_order <- prime_order.
clone ScalarAction.ZModE.ZModpField as F.
import G2 ScalarAction ScalarAction.ZModE.

(* Inputs available to the reduction: the challenge point D, the saved offset
   u and a known setup coefficient a (rho times a coordinate exponent). *)
op embedded_coordinate (D : group) (u a : exp) = (D * g ^ u) ^ a.

lemma embedding_correct (d u a : exp) :
  embedded_coordinate (g ^ d) u a = (g ^ a) ^ (d + u).
proof.
  rewrite /embedded_coordinate -expD -!expM.
  by rewrite F.mulrC.
qed.

(* The coordinate of relation (a) checked by both accepting transcripts. *)
op accepts_anchor (base anchor commitment : group) (c z : exp) =
  base ^ z = commitment * anchor ^ c.

op recover (c1 c2 z1 z2 u : exp) = (z1 - z2) / (c1 - c2) - u.

lemma fork_recovers_challenge (D commitment : group) (a u c1 c2 z1 z2 : exp) :
  a <> zero => c1 <> c2 =>
  accepts_anchor (g ^ a) (embedded_coordinate D u a) commitment c1 z1 =>
  accepts_anchor (g ^ a) (embedded_coordinate D u a) commitment c2 z2 =>
  g ^ (recover c1 c2 z1 z2 u) = D.
proof.
  move=> ha hc.
  rewrite /accepts_anchor /embedded_coordinate.
  move=> h1 h2.
  have linear : forall (c z : exp),
    (g ^ a) ^ z = commitment * (((D * g ^ u) ^ a) ^ c) =>
    z * a = loge commitment + c * (a * (loge D + u)).
  + move=> c z accepts.
    have eqlog : loge ((g ^ a) ^ z) = loge (commitment * (((D * g ^ u) ^ a) ^ c))
      by rewrite accepts.
    by move: eqlog; rewrite !logDr !logrzM !logDr !loggK logg1 !F.mulr1.
  have e1 := linear c1 z1 h1.
  have e2 := linear c2 z2 h2.
  have dz : z1 - z2 = (loge D + u) * (c1 - c2).
    apply (F.mulIf a ha).
    rewrite F.mulrBl e1 e2; ring.
  rewrite -(ScalarAction.expgK D).
  congr; rewrite /recover.
  rewrite dz.
  have hdiff : c1 - c2 <> zero by rewrite F.subr_eq0.
  by rewrite F.mulrK ?unitE // F.addrK.
qed.

clone ScalarAction.FDistr as Uniform.

(* One attempt, exposing the same rejection event as resampling a zero scalar. *)
module HeaderAttempt = {
  proc honest(a : exp) : group option = {
    var s;
    s <$ Uniform.dt;
    return if s = zero then None else Some ((g ^ a) ^ s);
  }

  proc embed(challenge : group, a : exp) : group option = {
    var u;
    u <$ Uniform.dt;
    return if challenge * g ^ u = e then None
           else Some (embedded_coordinate challenge u a);
  }
}.

lemma shifted_coordinate_attempt (d : exp) :
  equiv [HeaderAttempt.honest ~ HeaderAttempt.embed :
         ={a} /\ challenge{2} = g ^ d ==> ={res}].
proof.
  proc.
  rnd (fun (s : exp) => s - d) (fun (u : exp) => d + u).
  skip; progress; try ring.
  have shift : forall (s : exp), d + (s - d) = s by move=> s; ring.
  by rewrite embedding_correct -expD shift -(exp0 g) -pow_bij.
qed.
