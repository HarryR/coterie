
(* End-to-end probability statement for the abstract two-stage game. *)
require import AllCore Distr FMap FSet List StdOrder.
require import MessageBinding Blinder ProofProgramming BindingGame BindingFork BindingOverlay OverlayBridge.
import G2 ScalarAction ScalarAction.ZModE.

op remaining (eps : real) (b n : int) =
  let w=eps-b%r*((n+b)%r/(G2.order-1)%r)-b%r*((slots+b)%r/G2.order%r)-1%r/G2.order%r in
  if 0%r<=w then w else 0%r.

lemma smaller_success w p (y : real) : 0%r<=w<=p => 0%r<=y =>
  p^2/slots%r-p/G2.order%r<=y => w^2/slots%r-w/G2.order%r<=y.
proof.
  move=> bounds nonnegative fork.
  have invpos : 0%r<=inv slots%r by smt(slots_pos RealOrder.invr_ge0).
  have frac : forall (x : real), x^2/slots%r-x/G2.order%r =
    x*(x*inv slots%r-inv G2.order%r) by move=> x; ring.
  move: fork; rewrite !frac; smt().
qed.

section Binding.
declare module A <: CALLER{-O,-Header,-Auxiliary,-Input,-KeyOnlyFork,-Overlay,-Forward,
  -ForkLib.LRO,-ForkLib.Red,-ForkLib.ForkingLRO.FRO,-ForkLib.ForkingLRO.Log,
  -ForkLib.ForkingLRO.ForkStopping.Runner,-ForkLib.ForkingLRO.IForker,-ForkLib.IForkerRO}.

declare axiom material_ll : forall x data, is_lossless (material x data).
declare axiom commit_ll : forall h s m, is_lossless (commit h s m).
declare axiom sim_ll : forall h m, is_lossless (simcoins h m).
declare axiom kdf_ll : is_lossless key_distribution.
declare axiom caller_ll : forall (S <: SERVICES{-A}), islossless S.prepare =>
  islossless S.finish => islossless S.blinder => islossless S.kdf =>
  islossless S.gauge => islossless A(S).step.
declare axiom fixed_sim (h0 : hdr) (s0 : handle_secret) (m0 : tag) :
  honest_handle h0 s0 =>
  equiv[MainFS.Fixed.real ~ SimFixed.view :
    coins{1}=honest_tapes h0 s0 m0 /\ ctx{2}=(h0,m0) /\ ={c} ==> ={res}].
declare axiom caller_rewind :
  exists (enc : glob A -> ForkLib.state_t), injective enc /\
    (forall &m, Pr[A(Services(E)).save() @ &m :
       glob A=(glob A){m} /\ res=enc (glob A){m}]=1%r) /\
    (forall &m s (x : glob A), s=enc x =>
       Pr[A(Services(E)).restore(s) @ &m : glob A=x]=1%r) /\
    islossless A(Services(E)).restore.

local lemma stage_ll (I <: ORA{-A,-Auxiliary}) :
    islossless I.blinder => islossless I.prepare => islossless I.finish =>
    islossless A(Services(I)).step.
proof.
  move=> hb hp hf; apply (caller_ll (Services(I))) => //.
  + by proc; islossless; exact kdf_ll.
  by proc; islossless; exact Uniform.dt_ll.
qed.

local lemma run_ll (I <: ORA{-A,-Auxiliary}) :
  islossless I.blinder => islossless I.hash => islossless I.prepare => islossless I.finish =>
    islossless Ordinary(A,I).run.
proof.
  move=> hb hh hp hf; have stage := stage_ll I hb hp hf.
  have rd : islossless Direct(I).read by proc; islossless.
  proc; inline Phases(A,I).last Phases(A,I).next Phases(A,I).start.
  wp; call stage; wp; call rd.
  while (true) (slots-i); last by wp; call stage; inline *; auto; smt().
  move=> v; wp; call stage; wp; call rd; by auto; smt().
qed.

local lemma embedded_stage : islossless A(Services(E)).step.
proof.
  apply (stage_ll E).
  + by proc; islossless; smt(omit_ll).
  + have all_offsets : forall x, is_lossless (offsets x)
      by move=> x; rewrite -{1}(ScalarAction.expgK x) offsetsE omit_ll.
    proc; inline *; islossless; smt(material_ll omit_ll).
  by proc; inline *; islossless; smt(sim_ll Uniform.dt_ll).
qed.

lemma binding_to_trial (d : exp) &m :
  Input.dpub{m}=g^d => tau<>zero => first_exp<>zero => 0<=header_limit => 0<=blinder_limit =>
  remaining (Pr[Game(RealDraw,Honest,Ordinary(A)).main(false,g^d,(header_limit,blinder_limit,slots)) @ &m : res])
    header_limit blinder_limit <= Pr[Trial(Overlay(A)).run() @ &m : res].
proof.
  move=> init ht ha hb hn.
  have pre := binding_before_fork (Ordinary(A)) material_ll commit_ll sim_ll _ fixed_sim d
    header_limit blinder_limit slots &m ht ha hb hn _.
  + by move=> I; apply (run_ll I).
  + smt(slots_pos).
  have guess := final_guess A (g^d) &m.
  have shadow : Pr[Checked(A).run(g^d) @ &m : res] <= Pr[Shadow(A).run(g^d) @ &m : res]
    by byequiv (checked_shadow A (g^d)) => //.
  have transfer : Pr[Shadow(A).run(g^d) @ &m : res] = Pr[Trial(Overlay(A)).run() @ &m : res]
    by byequiv (shadow_trial A) => //; smt().
  rewrite /remaining; smt(ge0_mu).
qed.

lemma message_binding_fork (d : exp) &m :
  Input.dpub{m}=g^d => tau<>zero => first_exp<>zero => 0<=header_limit => 0<=blinder_limit =>
  let eps=Pr[Game(RealDraw,Honest,Ordinary(A)).main(false,g^d,(header_limit,blinder_limit,slots))
               @ &m : res] in
  let w=remaining eps header_limit blinder_limit in
  w^2/slots%r-w/G2.order%r <= Pr[Solve(Overlay(A)).run() @ &m : g^res=g^d].
proof.
  move=> init ht ha hb hn /=; rewrite -{3}init.
  apply (smaller_success _ (Pr[Trial(Overlay(A)).run() @ &m : res])).
  + split; first by rewrite /remaining; smt().
    move=> _; exact (binding_to_trial d &m init ht ha hb hn).
  + by rewrite Pr[mu_ge0].
  apply (key_only_bound (Overlay(A)) _ _ _ _ &m).
  + by proc; inline Phases(A,E).start E.init Auxiliary.init; islossless; exact embedded_stage.
  + by proc; inline Phases(A,E).next Engine.answer; islossless; exact embedded_stage.
  + by proc; inline Phases(A,E).last Engine.answer; islossless; exact embedded_stage.
  exact (overlay_rewind A caller_rewind).
qed.
end section Binding.
