(* Exponent coordinates in G1 relative to its fixed generator. *)
require import AllCore List IntDiv BitEncoding StdOrder.
require import MessageBinding.
import ScalarAction.ZModE BS2Int.

lemma double_open (m m' t t' h : exp) :
  m + t*h = m' + t'*h => m<>m' =>
  t'<>t /\ (m-m')/(t'-t) = h.
proof.
  move=> equal different.
  have dt : t'<>t by smt(F.addrI).
  split=> //.
  have hm : m = m' + t'*h - t*h by smt(F.addrK).
  rewrite hm; field; smt(F.subr_eq0).
qed.

op prefix_value (bits : bool list) = bs2int (rev bits).

lemma prefix_unique (p s : bool list) :
  size p=size s => 2^(size p)<=G2.order =>
  inzmod (prefix_value p)=inzmod (prefix_value s) => p=s.
proof.
  move=> len fits /(congr1 asint); rewrite !inzmodK /prefix_value.
  have small : forall bits, size bits=size p =>
    bs2int (rev bits) %% G2.order = bs2int (rev bits).
  + move=> bits same; apply pmod_small.
    have range := bs2int_range (rev bits).
    rewrite mem_range size_rev same in range.
    have [lo hi] := range.
    split; first exact lo.
    move=> _; exact (IntOrder.ltr_le_trans _ _ _ hi fits).
  have same : size s=size p by rewrite len.
  rewrite (small p (eq_refl _)) (small s same) => values.
  apply rev_inj.
  by rewrite -{1}(bs2intK (rev p)) size_rev len -(@size_rev s) values bs2intK.
qed.

lemma adjacent_openings (previous bitmask : exp) :
  (previous+previous+bitmask) - (previous+previous)=bitmask.
proof. ring. qed.


(* Coefficients represent commitments in generator coordinates. Appending the
   next bit doubles the previous prefix and adds the new opening. *)
op weighted (xs : exp list) = foldl (fun a t => a+a+t) zero xs.
lemma weighted_opening (xs : (bool * exp) list) (h : exp) :
  weighted (map (fun bt : bool * exp => inzmod (b2i bt.`1)+bt.`2*h) xs) =
    inzmod (prefix_value (map (fun bt : bool * exp => bt.`1) xs)) +
    weighted (map (fun bt : bool * exp => bt.`2) xs)*h.
proof.
  elim/last_ind: xs => [|xs [b t] ih].
  + by rewrite /weighted /prefix_value /= bs2int_nil -/(zero) F.mul0r F.addr0.
  rewrite !map_rcons /prefix_value rev_rcons bs2int_cons /weighted !foldl_rcons /=.
  rewrite /weighted /prefix_value in ih.
  have twice : forall (a : int), 2*a=a+a by move=> a; ring.
  rewrite twice !inzmodD ih; ring.
qed.

(* One-based levels. Truncating the vector at k leaves just the +x term. *)
op level_shift (k j : int) (x : exp) =
  if j=k then x else if j=k+1 then -(x+x) else zero.
lemma isolated_level (t shifted : int -> exp) (k n : int) (x : exp) :
  1<=k => 0<=n => shifted 0=t 0 =>
  (forall j, 1<=j<=n =>
    shifted j-t j=(shifted (j-1)-t (j-1))+(shifted (j-1)-t (j-1))+level_shift k j x) =>
  shifted n-t n=(if n=k then x else zero).
proof.
  move=> hk hn; elim: n hn => [|n hn ih].
  + by move=> -> _; rewrite ifF 1:/#; ring.
  move=> start recurrence.
  have prior : shifted n-t n=(if n=k then x else zero).
  + apply ih => //; move=> j range; apply recurrence; smt().
  rewrite (recurrence (n+1)) 1:/# /= prior /level_shift.
  case: (n=k) => eqn; [rewrite ifF 1:/# ifT 1:/# | case: (n+1=k) => eqk];
    simplify; try ring; smt(F.addr0 F.addrN).
qed.
