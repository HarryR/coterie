
(* Couple the bounded caller to the library's stoppable execution. *)
require import AllCore Distr FSet FMap List.
require import MessageBinding Blinder ProofProgramming BindingGame BindingFork BindingOverlay.
import G2 ScalarAction ScalarAction.ZModE.

module Shadow(A : CALLER) = {
  proc run(dpub : group) = {
    var k,i,c,f,j,h,sub,o;
    ForkLib.LRO.init(); Forward.observed <- empty;
    E.init(true,dpub,(header_limit,blinder_limit,slots)); Auxiliary.init();
    k <@ Phases(A,E).start(); i <- 1;
    while (i<slots) {
      c <@ Forward.read(k); k <@ Phases(A,E).next(c); i <- i+1;
    }
    c <@ Forward.read(k); f <@ Phases(A,E).last(c);
    j <- oget E.headers.[anchor f.`1]; h <- oget E.archive.[j]; sub <- None;
    if (!E.hit /\ !E.clash /\ anchor f.`1 \in E.headers /\ (f.`1,f.`2) \notin E.pairs) {
      sub <- Some (f,(h.`1.`2*first_exp,(oget E.secrets.[j]).`1));
    }
    o <- verdict dpub Forward.observed sub;
    return ForkLib.success_ro ForkLib.LRO.m o.`1;
  }
}.

lemma fresh_verdict dpub used ix hs us overlay real logged oracle (f : forgery) :
  well_formed dpub used ix hs us => consistent overlay real logged oracle =>
  anchor f.`1 \in ix => (f.`1,f.`2) \notin logged =>
  checked_input f \in overlay => verifies f (oget overlay.[checked_input f]) =>
  let i=oget ix.[anchor f.`1] in let h=oget hs.[i] in
  ForkLib.success_ro oracle
    (verdict dpub real (Some (f,(h.`1.`2*first_exp,(oget us.[i]).`1)))).`1.
proof.
  move=> wf [al [cv ag]] ih fresh known verifies_ok /=.
  pose k := checked_input f.
  have eq := fresh_agreement _ _ _ f al fresh.
  have opn := wf (anchor f.`1) ih.
  pose i := oget ix.[anchor f.`1]; pose h := oget hs.[i].
  have anchors : (stmt h).`1=f.`1.`1 /\ (stmt h).`2=f.`1.`2
    by move: opn; rewrite /anchor /=; smt().
  have recp : receipt dpub k (oget real.[k]) (h.`1.`2*first_exp,(oget us.[i]).`1,response f.`3).
  + apply accepted_receipt; smt().
  have pres : k \in real /\ Some k \in oracle by smt(domE).
  by rewrite /verdict /ForkLib.success_ro /=; smt().
qed.

section Coupling.
declare module A <: CALLER{-O,-Header,-Auxiliary,-Input,-KeyOnlyFork,-Overlay,-Forward,
  -ForkLib.LRO,-ForkLib.Red,-ForkLib.ForkingLRO.FRO,-ForkLib.ForkingLRO.Log,
  -ForkLib.ForkingLRO.ForkStopping.Runner,-ForkLib.ForkingLRO.IForker,-ForkLib.IForkerRO}.

lemma services_preserve d0 count real ro :
  hoare[A(Services(E)).step :
     E.q=slots /\ E.queries=count /\ E.challenge=d0 /\ first_exp<>zero /\
     well_formed d0 E.used E.headers E.archive E.secrets /\ consistent E.hashes real E.pairs ro
     ==> E.q=slots /\ E.queries=count /\ E.challenge=d0 /\
     well_formed d0 E.used E.headers E.archive E.secrets /\ consistent E.hashes real E.pairs ro].
proof.
  proc (E.q=slots /\ E.queries=count /\ E.challenge=d0 /\ first_exp<>zero /\
    well_formed d0 E.used E.headers E.archive E.secrets /\ consistent E.hashes real E.pairs ro) => //.
  + proc*; call prepare_provenance; auto; smt().
  + proc; sp 1; if; last by auto.
    inline Sim.prove; auto; progress; smt(program_pair mem_set).
  + by proc; if; auto; smt().
  + by proc; if; auto; smt().
  by proc; if; auto; smt().
qed.

lemma step_coupled d0 count real ro :
  equiv[A(Services(E)).step ~ A(Services(E)).step :
    ={arg,glob A,glob E,glob Auxiliary} /\
    (E.q=slots /\ E.queries=count /\ E.challenge=d0 /\ first_exp<>zero /\
     well_formed d0 E.used E.headers E.archive E.secrets /\ consistent E.hashes real E.pairs ro){2}
    ==> ={res,glob A,glob E,glob Auxiliary} /\
    (E.q=slots /\ E.queries=count /\ E.challenge=d0 /\
     well_formed d0 E.used E.headers E.archive E.secrets /\ consistent E.hashes real E.pairs ro){2}].
proof.
  conseq (_ : ={arg,glob A,glob E,glob Auxiliary} ==> ={res,glob A,glob E,glob Auxiliary})
    _ (services_preserve d0 count real ro) => //.
  by sim.
qed.

lemma checked_shadow d0 :
  equiv[Checked(A).run ~ Shadow(A).run :
    ={arg,glob A,glob E,glob Auxiliary} /\ dpub{1}=d0 /\ first_exp<>zero ==> res{1} => res{2}].
proof.
  proc; inline Ordinary(A,E).run.
  seq 4 6 : (={k,i} /\ 1<=i{2}<=slots /\ E.queries{2}<i{2} /\ dpub{2}=d0 /\ first_exp<>zero /\ ={glob A,glob E,glob Auxiliary} /\ (E.q=slots /\ E.challenge=d0 /\
    well_formed d0 E.used E.headers E.archive E.secrets /\
    consistent E.hashes Forward.observed E.pairs ForkLib.LRO.m){2}).
  + inline Phases(A,E).start; wp.
    call (step_coupled d0 0 empty empty); inline *; auto; progress;
      smt(emptyE mem_empty slots_pos).
  seq 1 1 : (={k,i} /\ i{2}=slots /\ E.queries{2}<slots /\ dpub{2}=d0 /\ first_exp<>zero /\ ={glob A,glob E,glob Auxiliary} /\ (E.q=slots /\ E.challenge=d0 /\
    well_formed d0 E.used E.headers E.archive E.secrets /\
    consistent E.hashes Forward.observed E.pairs ForkLib.LRO.m){2}).
  + while (={k,i} /\ 1<=i{2}<=slots /\ E.queries{2}<i{2} /\ dpub{2}=d0 /\ first_exp<>zero /\ ={glob A,glob E,glob Auxiliary} /\ (E.q=slots /\ E.challenge=d0 /\
    well_formed d0 E.used E.headers E.archive E.secrets /\
    consistent E.hashes Forward.observed E.pairs ForkLib.LRO.m){2}).
    + seq 1 1 : (r{1}=c{2} /\ ={i} /\ 1<=i{2}<slots /\ E.queries{2}<=i{2} /\ dpub{2}=d0 /\ first_exp<>zero /\ ={glob A,glob E,glob Auxiliary} /\ (E.q=slots /\ E.challenge=d0 /\
    well_formed d0 E.used E.headers E.archive E.secrets /\
    consistent E.hashes Forward.observed E.pairs ForkLib.LRO.m){2}).
      + exists* E.queries{2}; elim* => count.
        call (read_coupled count); auto; smt().
      inline Phases(A,E).next; wp.
      exists* E.queries{2},Forward.observed{2},ForkLib.LRO.m{2}; elim* => count real ro.
      call (step_coupled d0 count real ro); auto; smt().
    by auto; smt().
  seq 1 1 : (r{1}=c{2} /\ dpub{2}=d0 /\ first_exp<>zero /\ ={glob A,glob E,glob Auxiliary} /\ (E.q=slots /\ E.challenge=d0 /\
    well_formed d0 E.used E.headers E.archive E.secrets /\
    consistent E.hashes Forward.observed E.pairs ForkLib.LRO.m){2}).
  + exists* E.queries{2}; elim* => count.
    call (read_coupled count); auto; smt().
  inline Phases(A,E).last; wp.
  exists* E.queries{2},Forward.observed{2},ForkLib.LRO.m{2}; elim* => count real ro.
  call (step_coupled d0 count real ro); auto; progress; smt(fresh_verdict).
qed.

lemma shadow_trial :
  equiv[Shadow(A).run ~ Trial(Overlay(A)).run :
    ={glob A,glob E,glob Auxiliary} /\ dpub{1}=Input.dpub{2} ==> ={res}].
proof.
  proc; inline ForkLib.ForkStoppingRO.IRunnerRO ForkLib.ForkStoppingRO.RunnerRO Input.gen.
  seq 6 5 : (={glob E,glob Auxiliary,glob A,ForkLib.LRO.m} /\ i{1}=c{2} /\
     k{1}=q{2} /\ q{2}=Overlay.pending{2} /\ KeyOnlyFork.regs{2}=(dpub{1},q{2},Forward.observed{1})).
  + inline KeyOnlyFork(Overlay(A)).init Overlay(A).start; wp.
    call (_ : ={glob E,glob Auxiliary,glob A} ==> ={res,glob E,glob Auxiliary,glob A}); first by sim.
    by inline *; auto; smt().
  seq 1 1 : (={glob E,glob Auxiliary,glob A,ForkLib.LRO.m} /\ i{1}=c{2} /\
     k{1}=q{2} /\ q{2}=Overlay.pending{2} /\ KeyOnlyFork.regs{2}=(dpub{1},q{2},Forward.observed{1})).
  + while (={glob E,glob Auxiliary,glob A,ForkLib.LRO.m} /\ i{1}=c{2} /\
     k{1}=q{2} /\ q{2}=Overlay.pending{2} /\ KeyOnlyFork.regs{2}=(dpub{1},q{2},Forward.observed{1})).
    + inline Forward.read KeyOnlyFork(Overlay(A)).continue Overlay(A).next; wp.
      call (_ : ={arg,glob E,glob Auxiliary,glob A} ==> ={res,glob E,glob Auxiliary,glob A}); first by sim.
      wp; call (_ : ={arg,glob E} ==> ={res,glob E}); first by sim.
      wp; call (_ : ={arg,ForkLib.LRO.m} ==> ={res,ForkLib.LRO.m}); first by sim.
      by auto; smt().
    by auto; smt().
  inline Forward.read KeyOnlyFork(Overlay(A)).finish Overlay(A).last; wp.
  call (_ : ={arg,glob E,glob Auxiliary,glob A} ==> ={res,glob E}); first by sim.
  wp; call (_ : ={arg,glob E} ==> ={res,glob E}); first by sim.
  wp; call (_ : ={arg,ForkLib.LRO.m} ==> ={res,ForkLib.LRO.m}); first by sim.
  by auto; smt().
qed.

declare axiom caller_rewind :
  exists (enc : glob A -> ForkLib.state_t), injective enc /\
    (forall &m, Pr[A(Services(E)).save() @ &m :
       glob A=(glob A){m} /\ res=enc (glob A){m}]=1%r) /\
    (forall &m s (x : glob A), s=enc x =>
       Pr[A(Services(E)).restore(s) @ &m : glob A=x]=1%r) /\
    islossless A(Services(E)).restore.

lemma overlay_rewind :
  exists (enc : glob Overlay(A) -> ForkLib.state_t), injective enc /\
    (forall &m, Pr[Overlay(A).save() @ &m :
       glob Overlay(A)=(glob Overlay(A)){m} /\ res=enc (glob Overlay(A)){m}]=1%r) /\
    (forall &m s (x : glob Overlay(A)), s=enc x =>
       Pr[Overlay(A).restore(s) @ &m : glob Overlay(A)=x]=1%r) /\
    islossless Overlay(A).restore.
proof.
  elim caller_rewind => enc [inj [save [restore ll]]].
  pose snap := fun (x : glob Overlay(A)) =>
    let (a,archive,b,d,clash,closed,external,finishes,hashes,headers,hit,monitor,n,
         pairs,q,queries,secrets,seen,used,gauges,keys,pending,rho,u) = x in
    (enc a,pending,(d,(b,n,q,used,external,queries,finishes),
      (seen,hashes,archive,secrets,closed,headers,pairs),(hit,clash,monitor),(u,rho),(keys,gauges))).
  exists (fun (x : glob Overlay(A)) => encode_engine (snap x)).
  split.
  + move=> x y eq; have h := congr1 decode_engine _ _ eq; move: h.
    rewrite !engine_roundtrip /snap /=; smt().
  split.
  + move=> &m; byphoare (_ : (glob Overlay(A))=(glob Overlay(A)){m} ==> _) => //.
    proc; inline Engine.save; wp.
    call (: (glob A)=(glob A){m} ==> (glob A)=(glob A){m} /\ res=enc (glob A){m}).
    + bypr => &h eq; rewrite -eq; apply save.
    by auto; rewrite /snap /=.
  split; last by proc; inline Engine.restore; islossless.
  move=> &m s x ->; byphoare (_ : arg=encode_engine (snap x) ==> _) => //.
  proc; call (: arg=enc x.`1 ==> (glob A)=x.`1).
  + bypr => &h ->; by apply restore.
  inline Engine.restore; auto; rewrite /snap /=; move=> &h ->.
  rewrite engine_roundtrip /=; smt().
qed.
end section Coupling.
