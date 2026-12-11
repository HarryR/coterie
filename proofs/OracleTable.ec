(* A finite random-oracle cache seen before a fresh sample. *)
require import AllCore Distr FMap FSet List StdOrder.

lemma table_hit ['s 'k 'v] (d : 's distr) (key : 's -> 'k)
    (seen : ('k, 'v) fmap) (p : real) :
  injective key => 0%r <= p => (forall x, mu1 d x <= p) =>
  mu d (fun x => key x \in seen) <= (card (fdom seen))%r * p.
proof.
  move=> inj hp mass.
  have point_bound : forall k, mu1 (dmap d key) k <= p.
  + move=> k; case: (exists z, key z = k).
    + move=> [z <-]; rewrite (in_dmap1E_can _ _ (fun _ => z)) //.
      + by move=> y _; apply inj.
      exact (mass z).
    + move=> hn; rewrite dmap1E mu0_false //.
      by move=> x _; rewrite /(\o) /pred1; smt().
  rewrite cardE.
  apply (RealOrder.ler_trans (mu (dmap d key) (List.mem (elems (fdom seen))))).
  + rewrite dmapE; apply mu_le => z _ h.
    by rewrite /(\o) /= -FSet.memE mem_fdom.
  exact (mu_mem_le_mu1 _ _ _ point_bound).
qed.
