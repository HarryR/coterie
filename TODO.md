# To do

Priority assumes the next milestone is the ePrint paper and a reproducible reference suite for the subtree construction. The paper task can proceed independently of the rest.

## Open work in priority order

1. **Extend the prior-art comparison if the paper is to claim priority.** A focused search and a reading of the six closest papers (2026-12-11) found no earlier scheme that both hides the audience and lets a non-recipient verifier check that this sender may address it. [Related work](paper/README.md#related-work) compares Coterie with the two nearest lines, policy-compliant signatures and anonymous attribute-based signcryption, and makes no priority claim. The search did not cover paywalled venues, and organisational or hierarchical broadcast with sender restriction got one query.
2. **Pilot a machine-checked proof, then tackle the base reduction.** The modified CGW reduction has the greatest leverage for claims that use base hiding. First use a smaller identity to check the representation and tool fit. The dependency order and stopping point are below. This is follow-up assurance work and can proceed alongside publication.
3. **Save and restore issuer and arbitrator state.** Prioritize this when a deployment needs the same issuing or certification key after restart. Members can already re-accept stored credentials. For each authority, test that restoring its state under the same suite preserves the public key and interoperates with credentials or certificates issued before restart. For a TEE-backed issuer, establish whether restoration uses a sealed handle before designing a portable secret format. [Role interfaces](coterie/roles.py)
4. **Build an independent Rust implementation.** Start once there is a consumer or a second-implementation interoperability goal. First reproduce Tier 1 fields and receive the existing end-to-end deliveries on both curves. Then extend to sending and certification. The pinned [arkworks harness](experiments/arkworks/) already checks primitive encodings. It does not implement the Coterie construction.

**Done 2026-12-11.** Scalars are 32 bytes least significant byte first in both suites, as arkworks serialises them, and so is every integer the suites define themselves (hash-input lengths and counts, the reading of a digest). The stored vectors come in two tiers per curve: end to end, and with the blinder given so that nothing depends on the encoding of $\mathbb G_T$. The Pedersen commitment and the OR proof are cited from open copies of the originals. [Wire format](paper/README.md#wire-objects) · [vectors](tests/vectors/)

## Machine-checked security proofs

The manuscript contains written proofs and the review directory has algebraic and small-field checks. Neither constitutes a machine-checked reduction. Within priority 2, use this order.

| Order | Proof work | First result to check |
|---|---|---|
| 1 | Honest correctness and the counting lemma | Derive the mismatch count and exact recovery on a prefix match, with the bit and nonwrapping hypotheses explicit. This is a small tool pilot with a result the manuscript uses directly. |
| 2 | Modified base scheme’s reduction to DDH | Mechanize the statistical transition with public $T$ and an adaptively chosen challenge, including a key issued before the challenge. Then connect the DDH hybrids, abort probabilities and final advantage bound. Compare with [Appendix A](paper/README.md#cgw-transfer). |
| 3 | Sender masking, adapted certificates and the hiding games | Prove the distribution equalities with the adversary’s auxiliary state in view. Reuse the base theorem for outsider target hiding and exported-key secrecy, then tackle issuer hiding with certification state retained. |
| 4 | Restriction soundness | Formalize fresh-statement extraction with simulated honest broadcasts and both issuance histories after a fork. This is the most demanding tool requirement in the list. [Restriction soundness](paper/README.md#restriction-soundness) |

Try the pilot in **EasyCrypt**. Before a larger commitment, check that the same development can express the adaptive game and its oracle state. **SSProve** is the alternate candidate for the game proofs. **Lean/VCVio** is an alternative if the team wants the algebra and games in Lean. **AutoG&P** is worth a bounded investigation for the pairing-based reduction if its availability and applicability are confirmed. TLA+, Tamarin and ProVerif would address different modeling questions. No tool has been tried on this scheme. Estimate the larger effort after the pilot.

## Considered and set aside

These sections were in an earlier draft of the paper and were moved out when it was cut down to
one scheme and two modelled extensions. The unbuilt alternatives are design notes. The adopted member delivery and bit commitments are part of the current construction. Sizes are for compressed BN254 points and count a broadcast
**before** the sender's proof. "v1" is the first design, which is not in this repository. The
policy language was later restricted to bits with a counting table, which rules out some of the
encodings below as written.

The following order applies only if a deployment motivates another policy. The current paper and suite use the subtree construction.

| Disposition | Items and reason |
|---|---|
| First extension to investigate | **Depth limits.** These restrict the existing branch relation. Start with a public depth bound and work out which hidden choices still require a proof. |
| Later, for a concrete application | **Cross-subtree messaging**, including the clearance-gated variant, changes what a sender may address and which origin prefix a recipient learns. **Mandatory or forbidden recipients** need a precise enforcement goal. An issuer already has recovery power, which is distinct from giving an ordinary member audit access. |
| Separate research questions | **Rate limiting** introduces within-epoch linkability and needs a cross-epoch privacy argument. **Alternative encodings** (polynomial roots, Boolean formulas, high-fan-out levels) change key features, proof obligations or the bit-counting argument. Rank them only against a specified audience pattern and cost target. |
| Outside the present construction | **Recipient counting beyond depth, long allow/deny lists, payload rules and reply eligibility** each require capabilities beyond the stated subtree encapsulation. |
| Settled or superseded | **Member delivery and group orientation.** Stripping the certified broadcast and sending the member form directly are implemented. Moving bit commitments was adopted. The partial group moves and scalar-key variants are archived negative results. A full group exchange conflicts with the issuer’s post-setup $\mathbb G_1$ constraint. |

### Depth limits

"No wider than my depth-$j$ subtree": remove the don't-care branch for the first $j$ bits. "No narrower than depth $j$": remove the pinned branches below it, which forbids singling out one member. An exact public depth fixes which positions are pinned. At each pinned position the current sender relation still has distinct branches for a hidden zero and a hidden one. Removing the wildcard choice alone does not eliminate those OR proofs. Proof sizes for these variants have not been derived. [Sender relation, part (e)](paper/README.md#broadcast-verification)

### Showing membership of one subtree to another

Separate "whom I address" from "what I show about myself". The target block drops the tie to the sender's bits, so any subtree can be addressed. Separately, the sender opens the first few committed id bits, or proves they equal public values, so the proof shows which subtree they belong to. Receivers learn that prefix and nothing else. This is lateral messaging with a stated origin. Not modelled.

A natural combination with the clearance policy ("Broadcast radius set by the issuer" in the draft): cross-subtree addressing only for members holding a given clearance bit.

### Mandatory and forbidden recipients

- *A public key vector must be able to read every broadcast.* One equal-exponent statement with public weights. On this base layer an issuer can also hold the key for the all-zero vector, which decrypts everything, so audit access needs no statement
- *A public key vector must not be able to read it.* One inequality proof per excluded vector. Fine for one, impractical for a list

### Rate limiting

One broadcast per member per epoch needs a deterministic per-epoch tag that the sender proves is derived from their key, for example by pairing a key element with a hash of the epoch. It looks constructible, needs its own assumption for unlinkability across epochs, and is not worked out. Parked.

### Other ways to encode targets

The encodings explored on the old base layer are all zero tests, so they carry over:

- *Members as field elements, targets as roots of a polynomial.* Any set of members, in two more coordinates than the set has members; one member in constant size
- *Boolean formulas over id bits.* AND adds, OR multiplies; a formula of degree two needs every product of two bits as a key feature, degree three every product of three, and so on
- *A field element per tree level* instead of a bit, for trees with large fan-out: one coordinate per level. Equality of field elements cannot be tested by counting, so the weights would have to be random, and a sender who picks the weights can make them cancel. Open whether a sender can be forced to use weights it does not control

For any of them the generic sender statement is (d), "I am a recipient". Shape rules beyond that are per-encoding.

### What does not fit

- Counting recipients, except through depth
- Long allow-lists or deny-lists of members
- Anything about the payload
- "Only recipients of broadcast X may reply": not provable to the arbitrator, since the replier does not know X's randomness. Recipients of X could check it if the reply is keyed from X's derived point

### Size, and which group the broadcast lives in

In the current encoding the ciphertext grows with the number of coordinates. The following delivery options are already part of the scheme:

- The hub need not forward $\sigma'$ or most of $\mathsf{mpk}'$ to members. A member reads one element, $A_1'$, for the test in step 2 of $\mathsf{Receive}$, computes $[\rho]\mathsf{mpk}$ themselves and does not check the certificate ("Receive, and check" in the draft). What members receive is then $2\ell + 8$ elements of $\mathbb{G}_2$ and $\ell + 4$ of $\mathbb{G}_1$. For this the hash inside $\pi$ must cover $\mathsf{mpk}'$, which members can recompute, but not $\sigma'$. Everything else has to reach members, because they run the checks
- A direct sender can omit the certificate and transmit the member form. It still carries $A_1'$ for the receiver’s filter. [Broadcast costs](paper/README.md#cost)

**Why the ciphertext is in $\mathbb{G}_2$.** Decryption pairs every ciphertext element with a key element. An issuer limited to $\mathbb{G}_1$ produces both key parts in $\mathbb{G}_1$, so the whole ciphertext is in $\mathbb{G}_2$, and the public key with it, because the sender builds one from the other. On BN254 an element of $\mathbb{G}_2$ is twice the size of one of $\mathbb{G}_1$

**What moving it costs** (`experiments/g1broadcast.py`, on the generic check of `experiments/testability.py`):

| Attempt | Result |
|--------------------------------------|----------------------------------------------------------|
| A. Move part of it: $\vec{C}_i$, $\vec{U}$, $\vec{W}_i$ to $\mathbb{G}_1$; $\vec{C}_0$, $\vec{A}$ stay | The policy is testable by anyone with no key: $e(\vec{C}_i, \vec{A})$ against $e([x_i]\vec{U} + \vec{W}_i, \vec{C}_0)$ for a guessed $x_i$. The same shape as the break of the earlier variant c2 |
| A. Move only $[\rho]\mathsf{mpk}$ to $\mathbb{G}_1$ | The issuer is testable by anyone who has the issuers' public keys, the arbitrator included |
| B. Exchange everything: the orientation of [@CGW15], keys in $\mathbb{G}_2$ | Same relations as now, nothing given up; one comparison was run and the rest follows by exchanging the names of the groups. The issuer does 4 exponentiations in $\mathbb{G}_2$ per key |
| C. Hand out keys as scalars (defined below). No pairing in decryption, base layer in $\mathbb{G}_1$ only | Sound against one or two keys. Three keys that match nothing recover the derived point; four can test the policy |
| D. Move only the bit commitments | Same relations as before. Adopted; it is the scheme of the draft |

**Row C in detail.** The key for $\vec{y}$ is two pairs of scalars, and decryption is a combination in $\mathbb{G}_1$:

- $\vec{k}_0 \xleftarrow{\$} \mathbb{Z}_q^2$
- $\vec{k}_1 = \vec{k} + (\sum_i y_i \omega_i)\, \vec{k}_0$
- $\mathsf{sk} = (\vec{y}, \vec{k}_0, \vec{k}_1)$, the scalars behind $\vec{K}_0$ and $\vec{K}_1$
- $\hat{K} = \vec{k}_1 \cdot \vec{C}_0 - \vec{k}_0 \cdot \sum_i [y_i]\vec{C}_i$

The hidden $r$ in $\vec{K}_0 = [\vec{v} r]G_1$ is exactly what stops pooling. Once $\vec{k}_0$ is known as a scalar, three key holders, none of whom can decrypt and marked here by a superscript $(1)$, $(2)$, $(3)$, solve for weights $\lambda_j$ satisfying

- $\sum_j \lambda_j = 1$
- $\sum_j \lambda_j\, \langle \vec{x}, \vec{y}^{(j)} \rangle\, \vec{k}_0^{(j)} = (0, 0)$

and then $\sum_j [\lambda_j] \hat{K}^{(j)}$ is the derived point. By counting equations, about $2\ell + 3$ keys determine the whole master secret; that last figure was not run. Revealing $\vec{k}_0$ while keeping $\vec{K}_1$ in the group pools the same way and also forces the split of row A; that is argued and was not run.

**Bytes**, compressed BN254 (32 for $\mathbb{G}_1$, 64 for $\mathbb{G}_2$), before $\pi$:

| Layout | Broadcast | Bytes |
|-----------------------------------|----------------------------------------|---------------------|
| v1 | $3\ell + 11$ in $\mathbb{G}_2$, 3 in $\mathbb{G}_1$ | $192\ell + 800$ |
| The draft's scheme with one commitment per bit in $\mathbb{G}_2$ | $6\ell + 14$ in $\mathbb{G}_2$, 5 in $\mathbb{G}_1$ | $384\ell + 1056$ |
| The draft's scheme, sender to arbitrator | $4\ell + 16$ in $\mathbb{G}_2$, $\ell + 5$ in $\mathbb{G}_1$ | $288\ell + 1184$ |
| The draft's scheme, arbitrator to members | $2\ell + 8$ in $\mathbb{G}_2$, $\ell + 4$ in $\mathbb{G}_1$ | $160\ell + 640$ |
| B, keys in $\mathbb{G}_2$ | about $5\ell + 16$ in $\mathbb{G}_1$, 5 in $\mathbb{G}_2$ | about $160\ell + 830$ |
| C, scalar keys | about $5\ell + 13$ in $\mathbb{G}_1$, 1 in $\mathbb{G}_2$ | about $160\ell + 480$ |

The counts for B and C are estimates of how the rest of the flow would re-form; neither is implemented.

**Reading it.** B is the only way to halve the broadcast with the proof of [@CGW15] intact. It moves cost from every broadcast to once per member, and whether 4 exponentiations in $\mathbb{G}_2$ fit in the issuer contract is a gas measurement not made here. C is the smallest and cheapest, with no pairings for receivers and no group operations for the issuer, but pooled keys open anything again, three of them where v1 needed two, and it leaves the proof of [@CGW15] behind.
