(* From a special honest-verifier simulator to a fresh-input simulator for
   Fiat--Shamir. Wrap the statement and tag into the typed commitment key.
   The real prover samples its commitment and response function before hashing. *)
require import AllCore Distr FMap.
require import MessageBinding.
import ScalarAction.
abstract theory FreshFS.
type key, answer, context.
type tape = key * (exp -> answer).
module Fixed = {
  proc real(coins : tape distr, c : exp) = {
    var t; t <$ coins; return (t.`1,t.`2 c);
  }
}.
module FS = {
  proc real(coins : tape distr, seen : (key,exp) fmap) = {
    var t,c; t <$ coins;
    if (t.`1 \in seen) { c <- oget seen.[t.`1]; }
    else { c <$ Uniform.dt; }
    return (t.`1,c,t.`2 c);
  }
  proc fresh(coins : tape distr) = {
    var c,t; c <$ Uniform.dt; t <@ Fixed.real(coins,c);
    return (t.`1,c,t.`2);
  }
}.
module type FIXED_SIM = { proc view(ctx : context, c : exp) : key * answer }.
module Program(S : FIXED_SIM) = {
  proc simulate(ctx : context) = {
    var c,t; c <$ Uniform.dt; t <@ S.view(ctx,c);
    return (t.`1,c,t.`2);
  }
}.
lemma fs_fresh (S <: FIXED_SIM) (coins0 : tape distr) (ctx0 : context)
    (tab : (key,exp) fmap) :
  equiv[Fixed.real ~ S.view : coins{1}=coins0 /\ ctx{2}=ctx0 /\ ={c}
       ==> ={res}] =>
  equiv[FS.real ~ Program(S).simulate : coins{1}=coins0 /\ ctx{2}=ctx0 /\ seen{1}=tab
       ==> res{2}.`1 \notin tab => ={res}].
proof.
  move=> special.
  transitivity FS.fresh
    (={coins} /\ seen{1}=tab ==> res{2}.`1 \notin tab => ={res})
    (coins{1}=coins0 /\ ctx{2}=ctx0 ==> ={res}) => //.
  + smt().
  + proc; inline Fixed.real; swap{2} 4 -1; swap{2} 1 2.
    seq 1 2 : (t{1}=t0{2} /\ seen{1}=tab); first by rnd; auto.
    if{1}; [wp; rnd{2} | wp; rnd]; skip; progress; smt(Uniform.dt_ll).
  proc; call special; rnd; skip; smt().
qed.
end FreshFS.
