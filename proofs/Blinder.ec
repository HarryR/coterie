(* One honest-header query in the message-binding reduction. *)
require import AllCore List Distr FSet FMap StdOrder.
require import MessageBinding OracleTable.
import G2 ScalarAction ScalarAction.ZModE.

(* pair1 represents X |-> e(G1,X). For a fixed generator, nondegeneracy
   makes this an injection. No inverse is available to the simulator. *)
type target.
op pair1 : group -> target.
axiom pair1_injective : injective pair1.

op omit (x : exp) = dcond Uniform.dt (predC (pred1 x)).
op offsets (challenge : group) =
  dcond Uniform.dt (fun u : exp => challenge * g ^ u <> e).
op raw (tau z : exp) = pair1 (g ^ (tau * z)).
op real_coords (z : exp) (coeff : exp list) =
  map (fun a => g ^ (a * z)) coeff.
op embed_coords (challenge : group) (u rho : exp) (coeff : exp list) =
  map (fun a => embedded_coordinate challenge u (rho * a)) coeff.

lemma offsetsE (d : exp) : offsets (g ^ d) = omit (-d).
proof.
  rewrite /offsets /omit; apply eq_dcond => u _.
  rewrite /= -expD -(exp0 g) -pow_bij /predC /pred1 /=.
  smt(F.addr_eq0 F.opprK).
qed.

lemma order_gt1 : 1 < G2.order by smt(IntDiv.gt1_prime prime_order).

lemma omit1 (a x : exp) :
  mu1 (omit a) x = if x = a then 0%r else 1%r / (G2.order - 1)%r.
proof.
  rewrite /omit dcond1E mu_not Uniform.dt_ll !Uniform.dt1E /predC /pred1 /=.
  case: (x = a) => // _.
  rewrite fromintD /=; field; smt(order_gt1).
qed.

lemma omit_supp (a x : exp) : x \in omit a <=> x <> a.
proof. by rewrite /omit dcond_supp Uniform.dt_fu /predC /pred1. qed.

lemma omit_ll (a : exp) : is_lossless (omit a).
proof.
  apply dcond_ll; rewrite mu_not Uniform.dt_ll Uniform.dt1E.
  have hq : 1%r < G2.order%r by smt(order_gt1).
  have h : 1%r / G2.order%r < 1%r by rewrite RealOrder.ltr_pdivr_mulr /#.
  smt().
qed.

lemma raw_inj tau : tau <> zero => injective (raw tau).
proof.
  move=> hn x y @/raw h.
  apply (F.mulfI tau hn); apply/pow_bij; exact (pair1_injective _ _ h).
qed.

lemma raw_embed d u rho tau :
  pair1 ((g ^ d * g ^ u) ^ (rho * tau)) = raw tau (rho * (d + u)).
proof. rewrite /raw -expD -expM; congr; congr; ring. qed.

lemma coords_embed d u rho coeff :
  embed_coords (g ^ d) u rho coeff = real_coords (rho * (d + u)) coeff.
proof.
  rewrite /embed_coords /real_coords; apply eq_in_map => a _.
  rewrite /= /embedded_coordinate -expD -expM; congr; ring.
qed.

type table = (target, exp) fmap.

module Header = {
  (* Private bookkeeping for the coupling and later extraction. *)
  var honest_z, saved_u, saved_rho : exp

  (* The real sender reads a cached answer on a hit. Pre-sampling a candidate
     blinder even on a hit only discards an independent lossless sample. *)
  proc real(tau : exp, coeff : exp list, seen : table) = {
    var z, rho, k;
    z <$ omit zero;
    k <- raw tau z;
    rho <$ omit zero;
    honest_z <- z;
    if (k \in seen) { rho <- oget seen.[k]; }
    return (k, rho, real_coords z coeff, seen.[k <- rho]);
  }

  (* Honest experiment stopped on the first occupied input. *)
  proc honest(tau : exp, coeff : exp list, seen : table) = {
    var z, rho, k;
    z <$ omit zero;
    k <- raw tau z;
    rho <$ omit zero;
    honest_z <- z;
    return if k \in seen then None
           else Some (k, rho, real_coords z coeff, seen.[k <- rho]);
  }

  proc embedded(challenge : group, tau : exp, coeff : exp list, seen : table) = {
    var u, rho, k;
    rho <$ omit zero;
    u <$ offsets challenge;
    k <- pair1 ((challenge * g ^ u) ^ (rho * tau));
    saved_u <- u;
    saved_rho <- rho;
    return if k \in seen then None
           else Some (k, rho, embed_coords challenge u rho coeff, seen.[k <- rho]);
  }
}.

lemma cancel_offset r d u : r <> zero => r * (d + u) / r - d = u.
proof. move=> hr; field; assumption. qed.

lemma cancel_scale r d z : r <> zero => r * (d + (z / r - d)) = z.
proof. move=> hr; field; assumption. qed.

lemma offset_valid r d z : r <> zero => z <> zero => z / r - d <> -d.
proof.
  move=> hr hz; apply/negP => he.
  have := cancel_scale r d z hr; rewrite he F.addrN F.mulr0; smt().
qed.

lemma joint_header (d : exp) :
  equiv [Header.honest ~ Header.embedded :
    ={tau, coeff, seen} /\ challenge{2} = g ^ d ==>
    ={res} /\ Header.honest_z{1} = Header.saved_rho{2} * (d + Header.saved_u{2})].
proof.
  proc; swap{1} 3 -2; wp.
  rnd (fun (z : exp) => z / rho{1} - d)
      (fun (u : exp) => rho{1} * (d + u)).
  rnd; skip; progress; move/omit_supp: H => hr.
  + by rewrite cancel_offset.
  + rewrite offsetsE omit_supp in H2.
    rewrite offsetsE !omit1; smt(F.mulf_eq0 F.addr_eq0 F.opprK).
  + by rewrite offsetsE omit_supp; apply offset_valid; smt(omit_supp).
  + by rewrite cancel_scale.
  + by rewrite raw_embed coords_embed cancel_scale.
qed.

lemma occupied_bound tau (seen : table) : tau <> zero =>
  mu (omit zero) (fun z => raw tau z \in seen) <=
  (card (fdom seen))%r * (1%r / (G2.order - 1)%r).
proof.
  move=> ht; apply table_hit.
  + exact (raw_inj tau ht).
  + smt(order_gt1).
  by move=> z; rewrite omit1; case: (z = zero) => // _; smt(order_gt1).
qed.

lemma real_until_occupied (seen0 : table) :
  equiv [Header.real ~ Header.honest :
    ={tau, coeff, seen} /\ seen{1} = seen0 ==>
    res{2} = (if res{1}.`1 \in seen0 then None else Some res{1}) /\ ={Header.honest_z}].
proof.
  by proc; wp; rnd; wp; rnd; skip; progress; rewrite H3.
qed.

lemma honest_abort tau0 coeff0 seen0 &m : tau0 <> zero =>
  Pr[Header.honest(tau0, coeff0, seen0) @ &m : res = None] <=
  (card (fdom seen0))%r * (1%r / (G2.order - 1)%r).
proof.
  move=> ht; byphoare (_ : tau = tau0 /\ seen = seen0 ==> _) => //.
  proc; wp; swap 3 -2; wp; rnd (fun (z : exp) => raw tau0 z \in seen0); rnd; skip; progress.
  + exact (occupied_bound _ _ ht).
  smt().
qed.
