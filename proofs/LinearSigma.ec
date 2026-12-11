(* Log coordinates for reasoning about linear relations in products of
   prime-order groups. Neither prover nor verifier needs a discrete log. *)
require import AllCore Distr List.
require import MessageBinding.
import ScalarAction ScalarAction.ZModE.

type coord, equation.
type vec = coord -> exp.
type point = equation -> exp.
type linmap = vec -> point.
op plus (x y : vec) : vec = fun i => x i + y i.
op scale (a : exp) (x : vec) : vec = fun i => a * x i.
op linear (f : linmap) =
  (forall x y i, f (plus x y) i = f x i + f y i) /\
  (forall a x i, f (scale a x) i = a * f x i).
op reconstruct (f : linmap) (y : point) (c : exp) (z : vec) : point =
  fun i => f z i - c * y i.
op accepts (f : linmap) (y r : point) (c : exp) (z : vec) =
  reconstruct f y c z = r.
op possible f y r c = exists z, accepts f y r c z.

lemma false_unique (f : linmap) y r c1 c2 :
  linear f => !(exists w, f w = y) =>
  possible f y r c1 => possible f y r c2 => c1=c2.
proof.
  move=> [add mul] outside [z1 e1] [z2 e2].
  case: (c1=c2) => // ne.
  suff h : exists w, f w=y by smt().
  exists (scale ((one / (c1-c2))) (plus z1 (scale (-one) z2))).
  apply fun_ext => i; rewrite mul add mul.
  move: e1 e2; rewrite /accepts => /(congr1 (fun t : point => t i)) h1 /(congr1 (fun t : point => t i)) h2.
  rewrite /reconstruct /= in h1. rewrite /reconstruct /= in h2.
  have hd : c1-c2 <> zero by rewrite F.subr_eq0.
  have a1 : f z1 i = r i + c1 * y i by smt(F.subrK).
  have a2 : f z2 i = r i + c2 * y i by smt(F.subrK).
  have difference : f z1 i + (-one) * f z2 i = (c1-c2)*y i by
    rewrite a1 a2; ring.
  by rewrite difference; field; smt(F.subr_eq0).
qed.

op total (a : exp * exp * exp) = a.`1 + a.`2 + a.`3.
lemma three_false_unique f1 f2 f3 y1 y2 y3 r1 r2 r3
      (c d : exp * exp * exp) :
  linear f1 => linear f2 => linear f3 =>
  !(exists w, f1 w=y1) => !(exists w, f2 w=y2) => !(exists w, f3 w=y3) =>
  possible f1 y1 r1 c.`1 => possible f2 y2 r2 c.`2 => possible f3 y3 r3 c.`3 =>
  possible f1 y1 r1 d.`1 => possible f2 y2 r2 d.`2 => possible f3 y3 r3 d.`3 =>
  total c=total d.
proof. rewrite /total; smt(false_unique). qed.

(* The honest response is translation of a fresh uniform vector. The
   simulator samples the response directly and reconstructs the first message. *)
op shift (c : exp) (w k : vec) = plus k (scale c w).
lemma unshift c w k : shift (-c) w (shift c w k)=k.
proof. apply fun_ext => i; rewrite /shift /plus /scale; ring. qed.
lemma shiftK c w k : shift c w (shift (-c) w k)=k.
proof. by rewrite -{1}(F.opprK c) unshift. qed.
lemma reconstruct_shift f w c k : linear f =>
  reconstruct f (f w) c (shift c w k)=f k.
proof.
  move=> [add mul]; apply fun_ext => i.
  rewrite /reconstruct /shift add mul; ring.
qed.
(* FinT.enum_spec enumerates the finitely many witness coordinates once.
   Each coordinate of this witness-independent mask is a fresh field draw. *)
clone MUniFinFun as Masks with type t <- coord.
op uniform_masks : vec distr = Masks.dfun (fun _ => Uniform.dt).
lemma uniform_masks_full : is_full uniform_masks.
proof. rewrite /uniform_masks; apply Masks.dfun_fu => i; exact Uniform.dt_fu. qed.
lemma uniform_masks_funi : is_funiform uniform_masks.
proof. apply is_full_funiform; first exact uniform_masks_full.
  rewrite /uniform_masks; apply Masks.dfun_uni => i x y _ _; by rewrite !Uniform.dt1E. qed.
lemma uniform_masks_ll : is_lossless uniform_masks.
proof. rewrite /uniform_masks; apply Masks.dfun_ll => i; exact Uniform.dt_ll. qed.

module HV = {
  proc real(f : linmap, w : vec, c : exp, masks : vec distr) = {
    var k; k <$ masks; return (f k,shift c w k);
  }
  proc simulate(f : linmap, y : point, c : exp, masks : vec distr) = {
    var z; z <$ masks; return (reconstruct f y c z,z);
  }
}.
lemma special_hvzk :
  equiv[HV.real ~ HV.simulate : ={f,c,masks} /\ y{2}=f{1} w{1} /\
    linear f{1} /\ is_funiform masks{1} /\ is_full masks{1} ==> ={res}].
proof.
  proc; rnd (shift c{1} w{1}) (shift (-c{1}) w{1}); skip; progress;
    smt(unshift shiftK reconstruct_shift).
qed.

module Split = {
  (* In each procedure the two unconstrained challenges are drawn first.
     The result is always in the original branch order. *)
  proc left(c : exp) = {
    var b,d; b <$ Uniform.dt; d <$ Uniform.dt; return (c-b-d,b,d);
  }
  proc middle(c : exp) = {
    var a,d; a <$ Uniform.dt; d <$ Uniform.dt; return (a,c-a-d,d);
  }
  proc right(c : exp) = {
    var a,b; a <$ Uniform.dt; b <$ Uniform.dt; return (a,b,c-a-b);
  }
}.
lemma split_left_middle :
  equiv[Split.left ~ Split.middle : ={c} ==> ={res}].
proof.
  proc; swap 2 -1; rnd (fun b => c{1}-b-d{1}) (fun a => c{1}-a-d{1}).
  rnd; skip; progress; try ring; smt(Uniform.dt1E Uniform.dt_fu).
qed.
lemma split_middle_right :
  equiv[Split.middle ~ Split.right : ={c} ==> ={res}].
proof.
  proc; rnd (fun d => c{1}-a{1}-d) (fun b => c{1}-a{1}-b).
  rnd; skip; progress; try ring; smt(Uniform.dt1E Uniform.dt_fu).
qed.


(* Both parties return transcripts in public branch order. *)
module Or3 = {
  proc real(f : linmap, w : vec, f2 f3 : linmap, y2 y3 : point,
            c : exp, masks : vec distr) = {
    var shares,t1,t2,t3;
    shares <@ Split.left(c);
    t1 <@ HV.real(f,w,shares.`1,masks);
    t2 <@ HV.simulate(f2,y2,shares.`2,masks);
    t3 <@ HV.simulate(f3,y3,shares.`3,masks);
    return (shares,t1,t2,t3);
  }
  proc real_middle(f : linmap, y : point, f2 : linmap, w : vec, f3 : linmap, y3 : point,
                   c : exp, masks : vec distr) = {
    var shares,t1,t2,t3;
    shares <@ Split.middle(c);
    t1 <@ HV.simulate(f,y,shares.`1,masks);
    t2 <@ HV.real(f2,w,shares.`2,masks);
    t3 <@ HV.simulate(f3,y3,shares.`3,masks);
    return (shares,t1,t2,t3);
  }
  proc real_right(f : linmap, y : point, f2 : linmap, y2 : point, f3 : linmap, w : vec,
                  c : exp, masks : vec distr) = {
    var shares,t1,t2,t3;
    shares <@ Split.right(c);
    t1 <@ HV.simulate(f,y,shares.`1,masks);
    t2 <@ HV.simulate(f2,y2,shares.`2,masks);
    t3 <@ HV.real(f3,w,shares.`3,masks);
    return (shares,t1,t2,t3);
  }
  proc simulate(f : linmap, y : point, f2 f3 : linmap, y2 y3 : point,
                c : exp, masks : vec distr) = {
    var shares,t1,t2,t3;
    shares <@ Split.right(c);
    t1 <@ HV.simulate(f,y,shares.`1,masks);
    t2 <@ HV.simulate(f2,y2,shares.`2,masks);
    t3 <@ HV.simulate(f3,y3,shares.`3,masks);
    return (shares,t1,t2,t3);
  }
}.
lemma split_left_right :
  equiv[Split.left ~ Split.right : ={c} ==> ={res}].
proof.
  transitivity Split.middle (={c} ==> ={res}) (={c} ==> ={res})
    => //; [smt() | exact split_left_middle | exact split_middle_right].
qed.
lemma or3_hvzk :
  equiv[Or3.real ~ Or3.simulate : ={f,f2,f3,y2,y3,c,masks} /\
    y{2}=f{1} w{1} /\ linear f{1} /\ is_funiform masks{1} /\ is_full masks{1}
    ==> ={res}].
proof.
  proc; call (_ : true); first by sim.
  call (_ : true); first by sim.
  call special_hvzk; call split_left_right; auto.
qed.


lemma or3_middle_hvzk :
  equiv[Or3.real_middle ~ Or3.simulate : ={f,y,f2,f3,y3,c,masks} /\
    y2{2}=f2{1} w{1} /\ linear f2{1} /\ is_funiform masks{1} /\ is_full masks{1}
    ==> ={res}].
proof.
  proc; call (_ : true); first by sim.
  call special_hvzk; call (_ : true); first by sim.
  call split_middle_right; auto.
qed.

lemma or3_right_hvzk :
  equiv[Or3.real_right ~ Or3.simulate : ={f,y,f2,y2,f3,c,masks} /\
    y3{2}=f3{1} w{1} /\ linear f3{1} /\ is_funiform masks{1} /\ is_full masks{1}
    ==> ={res}].
proof.
  proc; call special_hvzk; call (_ : true); first by sim.
  call (_ : true); first by sim.
  call (_ : true); first by sim.
  auto.
qed.

(* A full fixed-challenge transcript has one common map and one three-way
   proof per position. Public maps can share inputs; all masks are fresh. *)
type branch = [ First | Middle | Last ].
type row = (linmap * point) * (linmap * point) * (linmap * point).
type opening = row * branch * vec.
op valid_row (o : opening) =
  let (r,b,w)=o in
  let fw=if b=First then r.`1 else if b=Middle then r.`2 else r.`3 in
  linear fw.`1 /\ fw.`1 w=fw.`2.

module Row = {
  proc real(o : opening,c : exp) = {
    var r,b,w,t; (r,b,w) <- o;
    if (b=First) {
      t <@ Or3.real(r.`1.`1,w,r.`2.`1,r.`3.`1,r.`2.`2,r.`3.`2,c,uniform_masks);
    } else {
      if (b=Middle) {
        t <@ Or3.real_middle(r.`1.`1,r.`1.`2,r.`2.`1,w,r.`3.`1,r.`3.`2,c,uniform_masks);
      } else {
        t <@ Or3.real_right(r.`1.`1,r.`1.`2,r.`2.`1,r.`2.`2,r.`3.`1,w,c,uniform_masks);
      }
    }
    return t;
  }
  proc simulate(r : row,c : exp) = {
    var t;
    t <@ Or3.simulate(r.`1.`1,r.`1.`2,r.`2.`1,r.`3.`1,r.`2.`2,r.`3.`2,c,uniform_masks);
    return t;
  }
}.
lemma row_hvzk :
  equiv[Row.real ~ Row.simulate : ={c} /\ r{2}=o{1}.`1 /\ valid_row o{1} ==> ={res}].
proof.
  proc; sp; if{1}.
  + call or3_hvzk; auto; smt(uniform_masks_full uniform_masks_funi).
  if{1}.
  + call or3_middle_hvzk; auto; smt(uniform_masks_full uniform_masks_funi).
  call or3_right_hvzk; auto; smt(uniform_masks_full uniform_masks_funi).
qed.

module Transcript = {
  proc real(f : linmap,w : vec,rows : opening list,c : exp) = {
    var common,ts,t;
    common <@ HV.real(f,w,c,uniform_masks); ts <- [];
    while (rows<>[]) {
      t <@ Row.real(head witness rows,c); ts <- rcons ts t; rows <- behead rows;
    }
    return (common,ts);
  }
  proc simulate(f : linmap,y : point,rows : row list,c : exp) = {
    var common,ts,t;
    common <@ HV.simulate(f,y,c,uniform_masks); ts <- [];
    while (rows<>[]) {
      t <@ Row.simulate(head witness rows,c); ts <- rcons ts t; rows <- behead rows;
    }
    return (common,ts);
  }
}.
op public_rows (os : opening list) = map (fun (o : opening) => o.`1) os.
lemma rows_nil os : (public_rows os=[]) = (os=[]) by case os.
lemma rows_step os : os<>[] => all valid_row os =>
  head witness (public_rows os)=(head witness os).`1 /\ valid_row (head witness os) /\
  public_rows (behead os)=behead (public_rows os) /\ all valid_row (behead os).
proof. by case os => //=; smt(). qed.

lemma transcript_hvzk :
  equiv[Transcript.real ~ Transcript.simulate :
    ={f,c} /\ linear f{1} /\ y{2}=f{1} w{1} /\ all valid_row rows{1} /\
    rows{2}=public_rows rows{1} ==> ={res}].
proof.
  proc; while (={common,c,ts} /\ all valid_row rows{1} /\
    rows{2}=public_rows rows{1}).
  + wp; call row_hvzk; skip; progress; smt(rows_step).
  wp; call special_hvzk; skip; progress; smt(uniform_masks_full uniform_masks_funi rows_nil).
qed.
