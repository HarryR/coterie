# Handover: the draft, and the proofs

For whoever takes over `DRAFTv2.md`. It says where the work is heading, what is settled, what
will still move, and how the paper is meant to be layered. Written 2026-12-10.

## Who does what from here

- **You** own `paper/DRAFTv2.md`: structure, wording, and the proofs if you take them on.
- **The code side** (`coterie/`, `tests/`, `experiments/`) stays with the implementation. It
  mirrors sections 2 and 3 function by function, with the draft's step numbers in the comments.
- If you change an algorithm in sections 2 or 3, say so, and the code follows. If the code or an
  experiment turns up a fact, you get the fact and decide where it goes in the paper.
- File names cited in the draft are allowed to be stale. It is a draft; do not spend time on them.

## What Coterie is, in the terms the paper should keep

- A **broadcast key encapsulation**. `Broadcast` outputs `(β, key)`. `Receive` outputs `key` or ⊥.
  There is no payload and no AEAD.
- `K` is the derived element of `G_T`. `key = KDF(K)` is the encapsulated key. They are never
  interchangeable: a candidate for `K` can be checked against the wire (5.8), so only "cannot be
  computed" is claimed of `K`, and "indistinguishable from random" is claimed of `key`.
- **Acceptance** means `Receive` output a key. That includes the receiver's own `Check` against
  their own issuer's public key. The test in step 2 of `Receive` is a filter and never evidence.

## Decisions that are settled

Please write to these and do not reopen them without the author.

1. **Bits only.** Key coordinates are bits; ciphertext coefficients are 0 or ±1. Larger alphabets
   (roots of unity, one coordinate per symbol) were explored and set aside as too many free
   variables. The payoff is that a policy's obligation is a finite counting table (4.1).
2. **No added cost.** Broadcast size, verification cost and key issuance cost may not go up.
   Two designs were rejected for that reason: a per-member test key (doubles issuance) and a
   hash tag on the wire (adds bytes). State the effect on those three costs before proposing
   anything.
3. **Members verify for themselves.** The arbitrator is trusted for one thing, not omitting
   broadcasts, and is deliberately blind. Everything a member concludes comes from `Check`
   against `[ρ]mpk` computed from their own issuer's key (5.7).
4. **The arbitrator is a topology, not the point.** There are three deployments: no arbitrator, an
   arbitrator that only relays, and one that relays and checks. The member's side is identical in
   all three. The abstract and section 1 should not make the arbitrator the centre of the scheme.
5. **Canonical `G_T` for BN254 is the fast libraries' form** (section 8): the tower, the pairing
   to the power `c`, arkworks' byte order. `py_ecc` is the outlier and adapts.

## The layering

The working word has been *strata*. Your advice to keep that word for where the paper needs a
formal term is taken; what matters is the structure it names.

The paper stays concrete. It presents one scheme end to end, the subtree policy, and does not
open with an abstract framework. Generality comes from each layer being a section that can be
read on its own and whose proof is used unchanged by the layer above.

| Layer | What it is | Where | What its proof is |
|---|---|---|---|
| Pairing group | An abstract Type-3 pairing | 2, notation | None |
| Base scheme and certificate | [CGW] with two changes; [FHS] | 2.1–2.3 | Inherited. One obligation: the two changes carry over |
| Membership core | Blinded key, (V0)–(V2), statements (a)–(c): "I hold a key from this issuer for the committed vector" | 3.3 step 5, 3.4 | Extraction gives a key satisfying (KeyEq), then payload hiding of [CGW]. Does not look at the policy |
| Policy | A menu per coordinate and its counting table. Subtree is the instance in the paper; clearance and channels are the others | 3.2, 4.1, 6.1, 6.2 | The counting lemma, plus one lemma per policy: the statements imply the allowed relation |
| Encapsulation | Derived `ρ`, the filter, `Receive` | 3.3, 3.5 | Hidden target, key secrecy, issuer hiding. None looks at the policy |
| Instantiation | Curve, canonical encodings, hashes; later the protocol for `π` | 8 | None; it is where interoperability lives |

How the security claims split across those layers:

- Hidden target, key secrecy and issuer hiding are proved once, for any policy.
- Sender anonymity is, for a fixed ciphertext vector, independence from which allowed key made it.
- Restriction soundness is a membership lemma (generic) plus a policy lemma (per policy).

So a new policy owes exactly four things: its encodings and who reads; its statements and the
policy lemma; its anonymity set; what a receiver inside the target learns. The last two do differ
by policy. With clearance the anonymity set shrinks to members holding the clearance, and the
depth-hiding gap of 4.3 belongs to the subtree policy, not to the scheme.

A block of coordinates where the sender chooses coefficients freely cannot share a vector with a
restricted block: it would let the sender subtract from the count. That is why the policy
language is menus and not free coefficients (end of 4.1).

## On your four edits

All four are right, and so are the title and the three terms to preserve. Two notes:

- **Abstract.** Yours is better than the one in the file. Given decision 4, consider letting the
  recipient's own check carry as much weight as the arbitrator's, since the arbitrator may be
  absent. "Hub" in the current abstract should go either way.
- **Section 1 goals.** Renaming "Opaque sender" and "Opaque issuer" to sender anonymity and issuer
  hiding also needs the three-deployments sentence somewhere near the trust paragraph.

## What will still move

Do not polish these; they are expected to change.

- **`π`.** There is no protocol. Section 3.4 is a list of relations and the code's proof is a
  stand-in that carries the witness. Writing the protocol may restate (a)–(e).
- **Section 8.** Only BN254 is done, and arkworks was read, not run. Still to come: encodings of
  `G_1` and `G_2` for the proof's hash, a suite name that prefixes every domain-separation tag,
  and the two tiers of test vectors.
- **The package boundary.** A split into a small safe surface and a `hazmat` namespace is likely,
  and an AEAD envelope on top of the encapsulation is being considered. Appendix B will change.
- **Clearance and channels** may move from experiments into the package as policies.
- **Deferred by the author:** rate limiting (6.6) and the Solidity issuer.

## The proof work, if you take it

In the order I would do it. Section 7 of the draft has the same items.

1. **The two changes to [CGW] carry over** (keys in `G_1`, and `T` published in `G_2` in place of
   the paper's `G_T` element). Reviewed lemma by lemma with no failing step; the paper omits the
   proof of its Lemma 2, so that case is argued and not read. Needs writing.
2. **Restriction soundness as a game.** Freshness is over the proof statement, not the bytes of
   `β`, because the certificate is re-randomisable and outside the proof (4.5, 5.9). Then step 5
   as a reduction with extraction.
3. **Simulation-extractability** of the Fiat–Shamir proof with its ORs. Hiding proofs simulate
   senders while soundness extracts from the adversary, in one game.
4. **The random-oracle arguments** for `ρ = H_ρ(K)` and `key = KDF(K)`: 4.3 step 3 and the gap in
   4.4. Hidden target (4.3 step 2) needs no oracle; that argument came from an outside review and
   is worth keeping exactly.
5. **A definition of what a receiver inside the target may learn.** [CGW]'s notion excludes keys
   that decrypt, so depth hiding against recipients has generic evidence only.
6. **The protocol for `π`**, including one `s` shared across OR branches.

Facts the proofs must use, each of which was a real finding:

- `s = 0` breaks everything; (V0) is what excludes it (5.5).
- The issuer must use a fresh, non-zero `r` per key. With `r` repeated, three keys forge a fourth.
- The issuer issues only bit vectors. A key that is not bits gains no targets but reads as
  several members.
- `Setup` must exclude `aᵀuv = 0`, or every key decrypts everything.
- Statement (c) must be a proof of knowledge over four bases, or (V2) is satisfiable by anyone.
- A sender can widen a broadcast out of band by publishing `[s]U'` (5.10). It matters for
  policies that limit radius, not for the subtree policy.
- Nothing binds what an application sends under `key` (5.11).

## Evidence, and how to run it

From `sketch/`, on the project venv:

- `make test`: 61 tests. The exhaustive ones run on the symbolic curve at 2, 3 and 4 id bits; a
  smoke suite runs the same code on BN254.
- `make checks`: the scripts behind individual claims, including `experiments/gt_encoding.py`
  for section 8. The directories `review/` and `reference/` are local and not committed.
- `make checks-slow`: the two generic-group checks of what is testable in `G_T`.

The symbolic model and the generic checks say nothing about a non-generic attacker. That is
section 4, and those are sketches.

## Writing conventions the author asked for

- Every algorithm has a signature with its full input and output; "→ X or ⊥" where it can reject.
- One assignment per list item, and no full stop after a line that ends in a formula.
- Scalars lowercase, points uppercase, vectors with an arrow, `[x]P` for a scalar multiple,
  `Z_q` for the scalar field, a prime for the sender's re-randomised or blinded version.
- Readers are implementers used to protocol and curve-level writing, not to matrix notation.
