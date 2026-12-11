# Coterie proofs in EasyCrypt

On a fresh clone, initialize the pinned Firsov–Janků submodule. From the repository root, run

```sh
git submodule update --init
make proofs
```

From this directory, run `make check`. Docker fetches the test image of the upstream
[EasyCrypt `r2026.03` release](https://github.com/EasyCrypt/easycrypt/releases/tag/r2026.03)
on first use. The Makefile pins its digest. The checker
runs offline, mounts only this directory read-only, and compiles every `.ec`
file in a temporary directory inside the container. The build rejects the proof escape `admit` and appends a declaration to each temporary copy so an unfinished proof at end of file fails the check.

## Message binding

The first theory, [MessageBinding.ec](MessageBinding.ec), covers the shifted discrete-log challenge in
[Binding a message to an honest broadcast](../paper/README.md#message-binding).
It uses EasyCrypt’s cyclic-group theory and assumes that the group order is
prime. Group operations are written multiplicatively. Thus `g ^ d` denotes
the paper’s point $[d]G_2$.

| Checked result | Correspondence to the paper |
|---|---|
| `embedding_correct` | Given the public challenge $D$, offset $u$ and a known coefficient $a$, the reduction computes $(Dg^u)^a$. If $D=g^d$, this is $(g^a)^{d+u}$, the honest coordinate for encryption scalar $d+u$. |
| `shifted_coordinate_attempt` | For every fixed $d$ and coefficient $a$, one honest sampling attempt and one embedded attempt have identical output distributions, including rejection. The coupling pairs an honest draw $s$ with $u=s-d$. The embedded procedure receives only $D$ and $a$. |
| `fork_recovers_challenge` | Suppose two accepting transcripts share the first message for relation (a) and its logged anchor. For $a\ne0$ and distinct challenges, the response difference divided by the challenge difference, less the saved offset, is a discrete log of $D$. |

The nonzero coefficient in the last theorem is the exponent of the first
blinded public-key coordinate. The extractor uses the challenges, responses and
saved offset. Discrete logarithms appear in the reasoning about group equality.

## The two-stage game

`binding_before_fork`, in [BindingGame.ec](BindingGame.ec), compares the real and embedded games for any lossless
adaptive caller. It checks

$$
\Pr[\mathrm{win}_{\rm real}] \le
\Pr[\mathrm{win}_{\rm embedded} \land \neg\mathrm{hit} \land \neg\mathrm{clash}]
+ \frac{B(N+B)}{q-1} + \frac{B(Q+B)}q .
$$

Here $q$ is the group order, $B$ counts preparations, $N$ bounds external
blinder insertions and $Q$ bounds external proof-hash insertions. Repeat
queries read the cache. The game logs each prepared anchor, allows its handle
to finish once, and logs the statement–tag pair only on completion. Final
verification includes a fresh hash draw if the input has never been queried.
The abstract caller sees the raw point and blinder along with the public
header. Preparation jointly samples public fields and private witness material.
Only the challenger’s per-handle archive retains the witness material. On
finish the honest prover samples its commitments and a response function,
looks up the challenge and evaluates the response function at that challenge.
An occupied entry returns its cached challenge; a miss draws a uniform scalar.

The lemmas behind it are below. The header coupling is in [Blinder.ec](Blinder.ec), the
proof-hash input in [ProofProgramming.ec](ProofProgramming.ec) and the table bound in
[OracleTable.ec](OracleTable.ec).

| Checked result | Correspondence |
|---|---|
| `joint_header`, `prepare_match` | For an arbitrary prior blinder table, couple the honest ciphertext coordinates to the embedded ones. Preserve $z=\rho(d+u)$ for every archived handle, including abandoned and finished headers. |
| `blinder_loss` | With $i$ earlier preparations the live table has at most $N+i$ entries. A new raw point hits it with probability at most $(N+i)/(q-1)$. |
| `proof_loss` | Even after adaptive tag selection, the simulator's fresh scalar response makes the anchor commitment injective for fixed challenge and other coins. A finish hits a table of size $m$ with probability at most $m/q$. |
| `run_good` | The real and simulated callers have the same result up to either collision, conditional on the prover interface below. |

The algebra assumes prime group order and an injective fixed-generator
pairing map. The latter follows from nondegeneracy. The game additionally
requires nonzero setup exponents, lossless sampling and one prover hypothesis,
`fixed_sim`. For every honest header with its matching private material, every
tag and every fixed root challenge, the honest and simulated first messages
and proof responses have the same distribution. This hypothesis mentions
neither a hash table nor a fork. For every prior table, `fresh_sim` in
[BindingGame.ec](BindingGame.ec) applies `fs_fresh` from
[FreshSimulation.ec](FreshSimulation.ec) and proves agreement on a fresh simulated input.
`honest_cached` checks consistency at an occupied honest input.

## Forking the message-binding game

For every fixed discrete-log challenge $D=g^d$, initial memory and eligible adaptive caller, `message_binding_fork`, in [BindingReduction.ec](BindingReduction.ec), bounds the success of the executable reduction `Solve(Overlay(A))`. Write $\epsilon$ for the caller’s success in the real abstract game and put

$$
w=\max\!\left(0,\epsilon-\frac{B(N+B)}{q-1}-\frac{B(Q+B)}q-\frac1q\right).
$$

Then $\Pr[g^{\mathrm{Solve}}=D]\ge \max(0,w^2/Q-w/q)$. Here $Q\ge1$ counts **all** caller queries to the main proof hash, including repeats. A disjoint padding query fills unused slots. The verifier’s final guess is outside this budget. The bound also applies when $w<Q/q$, where only nonnegativity contributes. The reduction never receives $d$.

| Lemmas | Quantification and proof obligation |
|---|---|
| `accepted_receipt`, `extract_receipts` | For any verified transcript with a known nonzero base coefficient and matching embedded coordinate, its reconstructed first commitment satisfies relation (a). Any two such answers to the same query with different challenges yield $d$, using the first branch’s offset. |
| `key_only_valid`, `key_only_bound` | For any lossless, restorable $Q$-slot client, a win in `Trial` is verified against the forker’s lazy oracle. If that probability is $p$, `Solve` recovers $d$ with probability at least $p^2/Q-p/q$. The client may propose any opening. The verifier checks it against $D$. There is no honest-proof oracle in this game. |
| `program_pair`, `replay_pair`, `fresh_agreement`, `forward_update` | For arbitrary caches and logged pairs, programming a simulated proof or replaying a real answer preserves agreement outside the log. The statement and tag are projections of the actual verifying query. |
| `prepare_provenance`, `fresh_verdict` | For every prepared anchor, the archive retains a matching nonzero base exponent and offset. A fresh pair accepted from the overlay at a known input passes the key-only verifier with that opening, even for an unfinished handle. |
| `unqueried_verify`, `final_guess` | For any fixed transcript at a missing input, a fresh answer matches the claimed challenge with probability at most $1/q$. The same upper bound on unqueried wins holds after any adaptive execution. |
| `read_coupled`, `checked_shadow`, `shadow_trial` | Couple each occupied, fresh or padded slot, then the whole bounded caller. The second execution replays each external query through the real oracle and interposes the private answer. Its final verdict is the library runner’s verdict. |
| `overlay_rewind`, `core_rewind` | For every restorable caller and every saved state, the wrappers restore the caller, pending query, embedded offsets, archive, logs, counters, private proof and blinder caches, and KDF and gauge tables. The library owns and forks the external oracle. |
| `binding_to_trial`, `message_binding_fork` | For every eligible caller and fixed $D$, compose the two adaptive losses, the final guess, the overlay transfer and the library fork. The discrete-log hardness assumption enters when interpreting the resulting solver’s success. |

The library is Firsov and Janků’s [*Forking Lemma in EasyCrypt*](https://eprint.iacr.org/2025/573), pinned at `d11ba91456723e8650ea957af20700a7f5e8b66a` as the submodule `fsec/`. Its forking theorem for a lazy random oracle is [ForkingRO.ec](fsec/proof/ForkingRO.ec). The two layers follow its Schnorr application: the key-only game is in [BindingFork.ec](BindingFork.ec), the private overlay in [BindingOverlay.ec](BindingOverlay.ec) and the transfer between the two games in [OverlayBridge.ec](OverlayBridge.ec).

### Assumptions of the fork and transfer

The following declarations are in addition to EasyCrypt’s foundational theories of probability, maps and arithmetic.

| Result | Declarations used |
|---|---|
| Group algebra, extraction and scalar sampling | The cyclic-group clone supplies `enum_spec` (renamed `elems_spec`), `mul1c`, `mulc1`, `mulcA`, `mulVc`, `mulcV`, `mulcC` and `monogenous`. Coterie declares `prime_order`. The earlier blinder loss also uses `pair1_injective`. |
| Programming, replay, provenance, final guess and transfer | These introduce no axiom identifying two game probabilities. Cache agreement follows from the code. Provenance uses the explicit nonzero-base hypothesis; scalar draws use the group’s uniform distribution. `slots_pos` supplies $Q\ge1$ for the bounded execution. |
| Save and restore | `engine_roundtrip` and `registers_roundtrip` assume that decoding a serialized state recovers it. `caller_rewind` requires injective serialization of the caller, exact save and restore on reachable encodings, and lossless restore. `overlay_rewind` and `core_rewind` prove this interface for the larger states. |
| Key-only fork | The section premises are `start_ll`, `next_ll`, `last_ll` and `client_rewind`. The fork library’s state encodings use `pair_st_inj`, `pair_st_can`, `int2st_inj`, `int2st_can`, `q2st_inj`, `q2st_can`, `r2st_inj` and `r2st_can`. Its positivity, losslessness and uniformity premises are discharged by `slots_pos`, `Uniform.dt_ll` and `Uniform.dt1E`. |
| Full reduction | In addition to the global group and codec declarations above, `message_binding_fork` takes `material_ll`, `commit_ll`, `sim_ll`, `kdf_ll`, `caller_ll`, `fixed_sim` and `caller_rewind`. Lossless oracle services give lossless caller steps. The theory derives `BindingGame.adv_ll` for the bounded runner and all four key-only section premises for its wrapper. The theorem also requires nonzero setup exponents and nonnegative budgets. |

## Sender transcripts and gauges

* `uniform_masks`, in [LinearSigma.ec](LinearSigma.ec), draws one independent uniform field element for each witness coordinate. Its full support, equal point masses and total mass one are checked under the finite coordinate enumeration `Masks.FinT.enum_spec`. Full support and equal point masses require a finite vector space. The enumeration lists every coordinate exactly once. The scalar distribution comes from the prime-order group.
* `transcript_hvzk`, in the same theory, covers every fixed root challenge, a common linear relation and a list of any length of three-branch positions. Each position can use a different true branch. `row_hvzk` checks all three against one simulator in public branch order. The simulator receives the public maps and statements; only the prover receives the branch selections and witnesses. This composition uses the mask enumeration and no additional simulation axiom.
* `adaptive_gauge_bound`, in [GaugeGame.ec](GaugeGame.ec), quantifies over an adaptive caller, a budget $Q_g\ge0$, and a fixed projection from each typed hash input to its relation and first messages. The caller queries a cached random oracle and returns an input and response. Acceptance of a false linear relation or a position with three false branches has probability at most $(Q_g+1)/q$. Each sampled input permits at most one challenge on a false statement. A repeated query reads the original answer and final verification can sample once. Selecting an all-false position from a malformed main statement must depend only on its hash input. The paper supplies that connection to the concrete ciphertext. The candidate and trial bounds it uses are in [GaugeBound.ec](GaugeBound.ec).
* `weighted_opening`, in [Origin.ec](Origin.ec), checks the weighted commitment for any list of bit openings and any generator coefficient. `double_open` extracts the generator’s discrete log from two different scalar messages, and `prefix_unique` proves injectivity for equal-length bit strings with $2^k\le q$. For any $k\ge1$ and any sequence obeying the prefix recurrence, `isolated_level` shows that adding $x$ at coordinate $k$ and $-2x$ at $k+1$ changes only level $k$. At the last coordinate the first addition suffices. The gauge game and these origin lemmas introduce no new scheme or caller axiom beyond the prime-order group and EasyCrypt’s standard theories. The membership reduction still supplies the fact that the disclosed credentials are bit vectors.

## Remaining obligations

1. Identify the concrete header/witness sampler, the verifier’s projections and the honest and simulated transcript encodings in the binding game. Applying the generic `transcript_hvzk` result to those encodings would discharge `fixed_sim` for the named suite. This includes relating the simulator’s independently sampled anchor response to its wire coordinate.
2. Instantiate the gauge game’s fixed projection with the concrete main statement and reach equation. Account for programming when honest reach proofs are supplied alongside a challenge.

## What backs each claim

Each claim of the paper has up to three kinds of support, strongest first.

* **Machine-checked**: an EasyCrypt lemma in this directory, for every group order. A lemma that is generic, or that rests on a declared hypothesis, is marked as such.
* **Computed**: a script in [checks/](checks/) that asserts and exits non-zero on failure. These are exhaustive runs in small fields, or polynomial identities on the symbolic curve of the package. They are evidence for the algebra a proof uses. They are not a proof of the reduction around it. Run them all with `make checks` from the repository root.
* **Argued**: stated and proved in the paper only.

### The claims

Each entry names the section of the paper and what supports it. A kind that is not listed under a claim has nothing for it yet.

* [Base scheme with public $T$](../paper/README.md#cgw-transfer)
  * **Computed:** [`base_scheme_transfer.py`](checks/base_scheme_transfer.py): the probabilities, the statistical middle step as an exact equality, the final experiment
  * **Argued only:** The two DDH embeddings and the hybrid as a whole
* [Sender proof transcript](../paper/README.md#subtree-transcript)
  * **Machine-checked:** Generic, not yet instantiated on the paper's maps: `transcript_hvzk` (common map and all positions at a fixed root challenge) and `false_unique` in [LinearSigma.ec](LinearSigma.ec), `fs_fresh` in [FreshSimulation.ec](FreshSimulation.ec)
  * **Computed:** [`subtree_transcript.py`](checks/subtree_transcript.py): completeness, size, field binding, simulation and extraction for every leaf and depth up to three id bits. [`statement_attacks.py`](checks/statement_attacks.py): why (V0) and the shared anchor are needed. [`construction_formulas.py`](checks/construction_formulas.py): the formulas as printed
  * **Argued only:** The fork and the simulation bound
* [Correctness](../paper/README.md#correctness)
  * **Computed:** [`construction_formulas.py`](checks/construction_formulas.py), [`derived_point_and_correctness.py`](checks/derived_point_and_correctness.py)
* [Restriction soundness](../paper/README.md#restriction-soundness)
  * **Computed:** [`membership_linear_system.py`](checks/membership_linear_system.py): no accepted blinded key for a vector without a credential. [`membership_keys.py`](checks/membership_keys.py): the representation of $S$, (KeyEq) implies decryption, and the control with a reused $r$
  * **Argued only:** Extraction beside simulated honest broadcasts, the fork, the separating challenge
* [Message binding](../paper/README.md#message-binding)
  * **Machine-checked:** `message_binding_fork` in [BindingReduction.ec](BindingReduction.ec): real abstract game through discrete-log extraction, conditional on fixed-challenge transcript simulation and caller rewindability
  * **Computed:** [`message_binding_embedding.py`](checks/message_binding_embedding.py): the package's public key and ciphertext have the form the theories assume
  * **Argued only:** Instantiating the public header, prover and verifier with the complete sender transcript; the additional cost of returning honest reach proofs
* [Reach gauges and prefix shape](../paper/README.md#gauge-security)
  * **Machine-checked:** `adaptive_gauge_bound` in [GaugeGame.ec](GaugeGame.ec): the cached-oracle game including the final verification
  * **Computed:** [`prefix_shape_and_reach.py`](checks/prefix_shape_and_reach.py): the concrete branch maps with their shared anchor, and the simulated law
  * **Argued only:** Selecting the relation from the concrete statement
* [Origin gauge](../paper/README.md#gauge-security)
  * **Machine-checked:** `weighted_opening`, `double_open`, `prefix_unique` and `isolated_level` in [Origin.ec](Origin.ec)
  * **Computed:** [`origin_gauge.py`](checks/origin_gauge.py): only the true prefix and scalar verify; the bound on the level and the bit condition are needed; the replay vector
  * **Argued only:** Use with the membership conclusion, the replay reduction, privacy with disclosures
* [Acceptance outside the target](../paper/README.md#receiver-game)
  * **Computed:** [`receiver_game.py`](checks/receiver_game.py)
  * **Argued only:** The deferred sampling of $r$
* [Receiver acceptance with feedback](../paper/README.md#receiver-feedback)
  * **Computed:** [`receiver_feedback.py`](checks/receiver_feedback.py)
  * **Argued only:** The coupling and the sum over positions
* [Sender anonymity](../paper/README.md#sender-anonymity)
  * **Computed:** [`hiding_relations.py`](checks/hiding_relations.py) (parts `open`, `all`), generic-group relations with controls
  * **Argued only:** The distribution argument
* [Hidden target, key secrecy, derived point](../paper/README.md#target-and-key-secrecy)
  * **Computed:** [`hiding_relations.py`](checks/hiding_relations.py) (part `recv`). [`derived_point_and_correctness.py`](checks/derived_point_and_correctness.py): a candidate point can be tested
  * **Argued only:** The reduction to the base scheme, the oracle coupling, the key-before-tag order
* [Issuer hiding](../paper/README.md#issuer-hiding)
  * **Computed:** [`hiding_relations.py`](checks/hiding_relations.py) (part `issuer`)
  * **Argued only:** The reduction
* [Several challenge broadcasts](../paper/README.md#several-broadcasts)
  * **Argued only:** All of it
* [Adversarial certification](../paper/README.md#chosen-arbitrator)
  * **Computed:** [`adversarial_certification.py`](checks/adversarial_certification.py): which certificates verify, why the identity check is needed, equal laws in the auxiliary experiment
  * **Argued only:** The DDH step
* [The certificate is the arbitrator's](../paper/README.md#local-verification)
  * **Computed:** [`arbitrator_certificate_attack.py`](checks/arbitrator_certificate_attack.py): the attack on a member who trusts it
* [Recipient privacy under the policy extensions](../paper/README.md#policy-scope)
  * **Computed:** [`recipient_privacy.py`](checks/recipient_privacy.py): the last step
  * **Argued only:** The extension simulators
