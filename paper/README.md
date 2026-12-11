---
author: |
  Harry Roberts\
  <eprints@midnight-labs.org>\
  <https://github.com/HarryR/coterie>
date: \today
abstract: |
  Coterie is a broadcast key-encapsulation scheme in which a member may
  address exactly the subtrees containing its leaf. An inner product counts
  mismatched prefix bits, so its zeroes select the recipients. A Fiat–Shamir
  proof binds the hidden prefix to the sender’s membership key while preserving
  anonymity among eligible senders. The sender can bind its encrypted message
  to that proof, and attach short proofs, called gauges, that show recipients
  how far a broadcast reaches or where in the tree it comes from. An optional
  arbitrator can verify the restriction for certified issuers. We prove issuer hiding for two honest
  candidate issuers even when the arbitrator chooses the common verification
  key and both certificates, provided it holds neither issuer secret nor a
  member credential from either issuer. We derive subtree correctness and
  extend the encoding to issuer-assigned clearance and channel requirements.
  We reduce weak attribute hiding of the modified base scheme to DDH in both
  source groups and analyze sender authorization and message binding in the
  classical random-oracle model. Broadcast size grows linearly with the id length
  and is independent of the number of recipients. With 16-bit ids and
  compressed BLS12-381 points, a member receives 9,664 bytes including the proof, and a
  certified broadcast occupies 13,552 bytes. Issuing a credential takes
  four exponentiations in $\mathbb G_1$. After ciphertext validation, a
  receiver computes one four-term pairing product for trial decryption and
  one exponentiation in $\mathbb G_2$ for the filter. Only a filter hit
  triggers proof verification.
---

# Coterie: Hidden-Target Broadcast


\newpage

::: columns

## Problem and setting {#setting}

Each member occupies a leaf of a binary tree. Its $\ell$-bit id $\vec{b} = (b_1, \dots, b_\ell)$ records the path from the root. The issuer assigns the member’s attributes. Under the subtree policy it assigns the leaf, and the sender chooses the prefix depth.

For example, leaf $1011$ may send to prefix $10$. Leaf $1000$ recovers the encapsulated key, while $1100$ has one mismatched prefix bit. Sending to $11$ would require a credential in that subtree.

A recipient that accepts a broadcast learns two things: a member under its issuer sent it, and its own leaf is addressed. It does not learn how far the broadcast reaches or where the sender sits. To leaf $1000$, a broadcast from $1011$ to prefix $10$ and one from $1111$ to the root look the same. A sender who wants its recipients to tell these apart attaches a *gauge*: a short proof that the target is no wider than a stated level of the tree, that it is at least as wide as a stated level, or that the sender's leaf has a stated prefix ([Gauges: showing reach and origin](#gauges)). The sender chooses which to attach and how much each shows.

**Roles**

* **Issuer.** Holds the master secret, assigns leaves and issues credentials. It can recover every honest broadcast key under its public key and determine the target.
* **Sender.** Holds a member credential and chooses a prefix on its leaf’s path. It can bind an application message to the broadcast as its *tag*, and attach gauges.
* **Receiver.** Trial-decrypts with its member credential. On a filter hit it checks the sender’s proof against its locally reconstructed issuer key, with the tag it was given, and can then check gauges.
* **Arbitrator.** Certifies issuer public keys and, in a checking deployment, runs $\mathsf{ArbCheck}$ before forwarding.

The intended deployment confines the issuer to a trusted execution environment (TEE) with group operations restricted to $\mathbb G_1$ after setup. We orient the base scheme accordingly. Issuing a credential takes four scalar multiplications in $\mathbb G_1$.

**Goals**

1. **Addressing.** Members of the addressed subtree recover the encapsulated key. [Correctness](#correctness) gives the point-recovery predicate and the probability of a false filter match.
2. **Hidden target.** For an adversary whose member keys match neither candidate subtree, the goal is indistinguishability of the two broadcasts. The issuer can determine the target. Hiding the depth from recipients who belong to both subtrees uses the separate coalition game of [Scope of the policy extensions](#policy-scope)
3. **Restricted senders.** A member accepts a fresh broadcast only if its target is a subtree on the path of a member key held by the sender ([Restriction soundness](#restriction-soundness)). A checking arbitrator enforces the same restriction. On the sender's path, depth 0 is the whole group, depth $\ell$ is the sender alone. A sender cannot address a neighbouring subtree
4. **Sender anonymity.** For a fixed honest issuer and target, broadcasts by two eligible members are indistinguishable under the proof-simulation hypothesis of [Sender anonymity](#sender-anonymity).
5. **Issuer hiding.** An arbitrator holding no credential or issuer secret from either candidate can verify a broadcast while its issuer remains hidden between the two honest issuers certified under the same arbitrator key ([Issuer hiding](#issuer-hiding) and [Adversarial certification](#chosen-arbitrator)). Senders establish validity themselves ([Certificates in a deployment](#certificate-flow)).
6. **Bound messages.** A sender can bind bytes of its choice to a broadcast, the *tag*: normally its message, encrypted under the encapsulated key. A recipient accepts only with that exact tag, and nobody but the originator can bind another to the same header, not even the other recipients, who hold the same key. The tag binds bytes to a broadcast; it does not name a person or say who composed the plaintext ([Binding a message to an honest broadcast](#message-binding)).
7. **Reach and origin, at the sender's choice.** A gauge shows recipients a bound on the target depth, or a prefix of the sender's leaf. A false gauge does not verify. Carried inside the encrypted message, a gauge is hidden from outsiders and relays, though not from the issuer, and among candidates that agree on what is shown, and on the visible lengths and choices, it reveals nothing further. Without one, acceptance says nothing about either ([What a gauge proves and what it reveals](#gauge-security)).

Given a full certified broadcast, a member can recognise its issuer even when the target excludes its leaf ([Members recognise their own issuer](#issuer-recognition)).

**Trust and deployment.** Members communicate directly, through a forwarding relay, or through a checking arbitrator of their choice. Members rely on either relay for delivery. In all three deployments recipients check against their own issuer’s public key before accepting ([Receive, and check](#receive)). The issuer takes no part in certification ([Certificates in a deployment](#certificate-flow)).

### Related work {#related-work}

In the inner-product encryption scheme of Chen, Gay, and Wee [@CGW15], the encryptor chooses the attribute vector. Coterie restricts that choice by binding the hidden prefix to a leaf for which the sender holds a credential. Under weak attribute hiding, adversarial keys must miss both candidate targets [@LOSTW10, def. 17; @OT11]. Full attribute hiding also allows keys matching both targets [@KSW07; @OT11]. A prime-order construction achieves the full notion under related assumptions [@CGW18]. For Coterie, [Scope of the policy extensions](#policy-scope) treats recipients with equal read outcomes directly.

Access control encryption uses a sanitizer to enforce who may send to whom [@DHO16]. In the construction of Fuchsbauer et al. [@FGKO17, sec. 3.3], the sender adapts an equivalence-class signature on the receiver’s public key and the sanitizer re-randomises the ciphertext. Issuer-hiding credentials conceal which issuer stands behind a credential [@BFGP22; @MBGLS23]. In the construction of Mir et al. [@MBGLS23], a verifier signs the issuer keys it accepts, and a user randomises its issuer key and adapts the signature when showing a credential. Coterie applies this certificate mechanism to the issuer’s encryption key. The arbitrator verifies the adapted certificate and forwards the ciphertext unchanged. A separate proof binds the hidden target to the sender’s credential.

Matchmaking encryption lets senders and receivers specify policies on one another’s attributes [@AFNV18]. Hidden-vector encryption places wildcard positions in the secret token [@BW07]. Coterie lets the sender choose the wildcard suffix at encryption time and prove that its leaf has the specified prefix. As in group signatures, the proof hides the member’s identity [@BMW03]. Coterie binds membership to the encapsulation and provides no opening procedure.

Two lines of work come closest to checking a sender's entitlement in private. Policy-compliant signatures let anyone verify that a signature exists only because the signer's attributes and a designated receiver's jointly satisfy a global policy, and reveal nothing else about the attributes [@BMW21; @BSW23]. They are built, as Coterie is, from predicate encryption, signatures and proofs. Their verifier takes both parties' public keys as input and nothing is encrypted, so there is one named receiver and no hidden audience. Anonymous attribute-based signcryption hides the signcryptor's attributes and the ciphertext's policy whatever the outcome of decryption, and yields matchmaking encryption for general policies [@LZAHC26]. There the check is made by a recipient who can decrypt, as in matchmaking encryption. Coterie has both verifiers: an arbitrator that learns neither the sender nor the audience, and each recipient. In the Signal private group system a server likewise confirms, without learning who is asking, that a user belongs to a group whose membership is hidden from it [@CPZ19]. The entitlement there is membership of that one group.

Private broadcast encryption hides the set of public keys selected by the encryptor [@BBW06]. Outsider-anonymous broadcast encryption hides that set from nonrecipients and can use a subset-cover tree [@FP12, defs. 3.1–3.4; @NNL01]. Full anonymity also covers recipients [@LPQ11]. Coterie shares the outsider goal and additionally restricts which tree prefixes each sender may select.

## Building blocks {#building-blocks}

**Notation.**

* $e: \mathbb{G}_1 \times \mathbb{G}_2 \to \mathbb{G}_T$ is a Type-3 pairing [@GPS06] of prime order $q$; the prime of the curve's base field plays no part until [Pairing Instantiation and Interoperability](#interoperability), where it is $p$
* $\mathbb{G}_1$ and $\mathbb{G}_2$ are written additively, with generators $G_1$ and $G_2$; $\mathbb{G}_T$ is written multiplicatively
* Scalars are in $\mathbb{Z}_q$. A superscript on it is always a shape: $\mathbb{Z}_q^2$ is pairs of scalars, $\mathbb{Z}_q^n$ vectors of length $n$, $\mathbb{Z}_q^{2 \times 2}$ matrices
* $\mathbb{Z}_q^\times$ is the non-zero scalars
* $r \xleftarrow{\$} \mathcal{D}$ means $r$ is sampled uniformly at random from the set $\mathcal{D}$
* Lowercase letters denote scalars, scalar vectors or matrices. Uppercase letters denote group elements or vectors of them. The scalar vector $\vec a$ and its image $\vec A=[\vec a]G_2$ illustrate this convention
* Arrows mark vectors. Components have no arrow, and the component index comes last: $C_{0,1}$ is the first component of $\vec C_0$
* $u$ and $\omega_i$ are $2 \times 2$ matrices of scalars and carry no mark. $u^\top$ is the transpose, $u^\top \vec{a}$ a matrix times a vector, and $\vec{a}^\top u\, \vec{v}$ a scalar
* $[r]R$ is the point $R$ multiplied by the scalar $r$. With a vector on either side it is taken componentwise: $[\vec{r}]R = ([r_1]R, [r_2]R)$ and $[r]\vec{R} = ([r]R_1, [r]R_2)$
* For pairs, $\vec{r} \cdot \vec{R}$ is the point $[r_1]R_1 + [r_2]R_2$. $\langle \vec{x}, \vec{y} \rangle$ is the inner product of two vectors of scalars, a scalar
* For pairs $\vec{L} \in \mathbb{G}_1^2$ and $\vec{R} \in \mathbb{G}_2^2$, $e(\vec{L}, \vec{R}) = e(L_1, R_1) \cdot e(L_2, R_2)$
* $1$ is the identity of $\mathbb{G}_T$. A *pairing-product check* tests $\prod_i e(L_i,R_i)=1$, using $e(-L,R)=e(L,R)^{-1}$ for an inverse term. Each verifier uses this identity test. A product of $k$ terms shares one final exponentiation across $k$ Miller loops
* Key derivation requires a canonical encoding of the sender’s derived point $K$ or the receiver’s trial point $\hat K$
* $0$ is the identity of $\mathbb{G}_1$ or $\mathbb{G}_2$ where a point is expected. For $K \in \mathbb{G}_T$, $K^s$ is the $s$-th power
* A prime marks the sender's re-randomised or blinded version of something: $\mathsf{mpk}'$ and its components $\vec{A}'$, $\vec{U}'$, $\vec{W}_i'$, $T'$; the certificate $\sigma'$; the key $\vec{K}_0'$, $\vec{K}_1'$
* $n = \ell + 1$ in [Building blocks](#building-blocks) to [Security boundaries and assumptions](#security-boundaries). [Broadcast radius set by the issuer (modelled)](#clearance) and [An issuer policy and a sender policy together (modelled)](#channels) use longer vectors and give their own $n$
* $\mathsf{F}(\text{inputs}) \to \text{outputs}$ is an algorithm. "$\to X$ or $\bot$" means it either outputs $X$ or stops and rejects

### Base layer {#base-scheme}

The weakly attribute-hiding zero-inner-product scheme of Chen, Gay, and Wee [@CGW15, Appendix C], instantiated under SXDH (the paper's parameter set to 1): DDH is hard in each source group [@BGMM05, assumption 1]

**$\mathsf{Setup}(n) \to (\mathsf{mpk}, \mathsf{msk})$**

1. $\vec{a}, \vec{v}, \vec{k} \xleftarrow{\$} \mathbb{Z}_q^2$
2. $u, \omega_1, \dots, \omega_n \xleftarrow{\$} \mathbb{Z}_q^{2 \times 2}$
3. If $\vec{a}^\top u\, \vec{v} = 0$: start again
4. $\vec{A} = [\vec{a}]G_2$
5. $\vec{U} = [u^\top \vec{a}]G_2$
6. $\vec{W}_i = [\omega_i^\top \vec{a}]G_2$ for $i = 1, \dots, n$
7. $T = [\vec{k}^\top \vec{a}]G_2$
8. $\mathsf{mpk} = (\vec{A}, \vec{U}, \vec{W}_1, \dots, \vec{W}_n, T)$
9. If any of the $2n + 5$ elements of $\mathsf{mpk}$ is the identity: start again
10. $\mathsf{msk} = (\vec{k}, \vec{v}, \omega_1, \dots, \omega_n)$

$\vec{A}$, $\vec{U}$ and each $\vec{W}_i$ are pairs in $\mathbb{G}_2^2$ and $T$ is one element, so $\mathsf{mpk}$ is $2n + 5$ elements of $\mathbb{G}_2$

Step 3 excludes a zero decryption factor. Step 9 ensures that each certified public component satisfies the nonidentity condition of $\mathsf{Sig.Verify}$ ([The arbitrator's certificate](#issuer-certificate)). [The modified CGW base scheme](#cgw-transfer) accounts for conditioning on successful setup.

**$\mathsf{KeyGen}(\mathsf{msk}, \vec{y}) \to \mathsf{sk}$**, for $\vec{y} \in \mathbb{Z}_q^n$

1. $r \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $\vec{K}_0 = [\vec{v} r]G_1$
3. $\vec{K}_1 = [\vec{k} + (\sum_i y_i \omega_i)\, \vec{v} r]G_1$
4. $\mathsf{sk} = (\vec{y}, \vec{K}_0, \vec{K}_1)$

Four exponentiations in $\mathbb{G}_1$. $r$ has to be fresh for every key ([Restriction soundness](#restriction-soundness)), and non-zero: with $r = 0$ the key is $[\vec{k}]G_1$ and decrypts everything

**$\mathsf{Enc}(\mathsf{mpk}, \vec{x}; s) \to (\mathsf{ct}, K)$**, for $\vec{x} \in \mathbb{Z}_q^n$ and randomness $s \in \mathbb{Z}_q^\times$

1. $\vec{C}_0 = [s]\vec{A}$
2. $\vec{C}_i = [s]([x_i]\vec{U} + \vec{W}_i)$ for $i = 1, \dots, n$
3. $\mathsf{ct} = (\vec{C}_0, \vec{C}_1, \dots, \vec{C}_n)$
4. $K = e(G_1, T)^s$

$K$ is the derived point

**$\mathsf{Dec}(\mathsf{sk}, \mathsf{ct}) \to \hat{K}$**

1. $\vec{C}_y = \sum_i [y_i]\vec{C}_i$
2. $\hat{K} = e(\vec{K}_1, \vec{C}_0) \cdot e(\vec{K}_0, -\vec{C}_y)$

$\mathsf{Dec}$ is one pairing product of four terms. It always outputs a point and never rejects. For a ciphertext made with $\vec{x}$ and $s$, and a key made with $\vec{y}$ and $r$:
$$\hat{K} = K \cdot e(G_1, G_2)^{-s\, r\, \langle \vec{x}, \vec{y} \rangle\, \vec{a}^\top u\, \vec{v}}$$
$s$, $r$ and $\vec{a}^\top u\, \vec{v}$ are non-zero by $\mathsf{Enc}$, $\mathsf{KeyGen}$ and $\mathsf{Setup}$, so $\hat{K} = K$ iff $\langle \vec{x}, \vec{y} \rangle = 0$ in $\mathbb{Z}_q$. Rejection comes later, in $\mathsf{Receive}$ ([Receive, and check](#receive))

**Changes to the CGW construction.**

* The groups are swapped, so keys are in $\mathbb{G}_1$
* The paper publishes $e(G_1, G_2)^{\vec{k}^\top \vec{a}}$ in $\mathbb{G}_T$. Here its preimage $T$ is published in $\mathbb{G}_2$, so that the arbitrator's certificate covers it

[The modified CGW base scheme](#cgw-transfer) accounts for both changes in the reductions.

**Notation in [@CGW15].** Capitals denote scalar matrices. Brackets $[\cdot]_1$ and $[\cdot]_2$ lift them into the source groups. The table accounts for the exchanged group indices.

| In this paper | In the [@CGW15] paper |
|---|---|
| $\vec{a}$, $\vec{v}$, $\vec{k}$ | $A$, $B$, $\mathbf{k}$ |
| $u$, $\omega_i$ | $U$, $W_i$ |
| $\vec{A}$, $\vec{U}$, $\vec{W}_i$ | $[A]_1$, $[U^\top A]_1$, $[W_i^\top A]_1$ |
| $T$ | not published; the paper has $e(g_1, g_2)^{\mathbf{k}^\top A}$ |
| $\vec{K}_0$, $\vec{K}_1$ | $[Br]_2$, $[\mathbf{k} + (\sum_i y_i W_i) B r]_2$ |
| $[r]G_1$, $[r]G_2$ | $[r]_2$, $[r]_1$ |

### A key can be checked against the public key {#key-verification}

**$\mathsf{KeyVerify}(\mathsf{mpk}, \mathsf{sk}) \to \mathsf{ok}$ or $\bot$**

1. If $\vec{y}$ does not have $n$ entries: output $\bot$
2. If $e(\vec{K}_0, \vec{U}) = 1$: output $\bot$
3. $\vec{W}_y = \sum_i [y_i]\vec{W}_i$
4. If (KeyEq) does not hold: output $\bot$
5. Output $\mathsf{ok}$
$$e(\vec{K}_1, \vec{A}) \cdot e(-G_1, T) \cdot e(-\vec{K}_0, \vec{W}_y) = 1 \tag{KeyEq}$$

(KeyEq) is a pairing-product check of five terms, and step 2 one of two terms that must fail. (KeyEq) is preserved when the whole public key is multiplied by a scalar

Step 2 lets a member confirm the two non-zero conditions without trusting the issuer's sampling: $e(\vec{K}_0, \vec{U}) = e(G_1, G_2)^{r\, \vec{a}^\top u\, \vec{v}}$, the factor in the exponent under $\mathsf{Dec}$

### The arbitrator's certificate {#issuer-certificate}

Signatures on equivalence classes: Scheme 1 of [@FHS14] with the two source groups exchanged, so the message is a vector $\vec{M} \in \mathbb{G}_2^h$. A signature on $\vec{M}$ can be adapted by anyone to a signature on $[\rho]\vec{M}$, and the adapted signature is distributed like a fresh one.

**$\mathsf{Sig.KeyGen}(h) \to (\mathsf{ask}, \mathsf{apk})$**

1. $\alpha_1, \dots, \alpha_h \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $X_i = [\alpha_i]G_1$ for $i = 1, \dots, h$
3. $\mathsf{ask} = (\alpha_1, \dots, \alpha_h)$
4. $\mathsf{apk} = (X_1, \dots, X_h)$

**$\mathsf{Sig.Sign}(\mathsf{ask}, \vec{M}) \to \sigma$**

1. $\phi \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $Z = [\phi] \sum_i [\alpha_i] M_i$
3. $Y_1 = [1/\phi]G_1$
4. $Y_2 = [1/\phi]G_2$
5. $\sigma = (Z, Y_1, Y_2)$

**$\mathsf{Sig.Verify}(\mathsf{apk}, \vec{M}, \sigma) \to \mathsf{ok}$ or $\bot$**

1. If $\vec{M}$ does not have $h$ entries, or any $M_i$ is the identity, or $Y_1$ is: output $\bot$
2. If $e(-Y_1, Z) \cdot \prod_i e(X_i, M_i) \ne 1$: output $\bot$
3. If $e(Y_1, G_2) \cdot e(-G_1, Y_2) \ne 1$: output $\bot$
4. Output $\mathsf{ok}$

**$\mathsf{Sig.Adapt}(\vec{M}, \sigma, \rho) \to (\vec{M}', \sigma')$**, for $\rho \in \mathbb{Z}_q^\times$

1. $\psi \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $\vec{M}' = [\rho]\vec{M}$
3. $Z' = [\psi\rho]Z$
4. $Y_1' = [1/\psi]Y_1$
5. $Y_2' = [1/\psi]Y_2$
6. $\sigma' = (Z', Y_1', Y_2')$

**What is taken from [@FHS14].** The statements there are for messages in $\mathbb{G}_1$. The scheme and its proofs treat the two source groups alike.

* *Unforgeability* is proved in the generic group model for Type-3 groups (theorem 2), and in the algebraic group model under a parametrised assumption [@BFR24]. There is evidence that no proof from a non-interactive assumption exists by standard techniques [@BFR25]
* *Adaptation* is perfect for every signature that verifies, under any public key, including one chosen by an adversary (definition 20, lemma 1). [Adversarial certification](#chosen-arbitrator) rederives this for the exchanged groups, and [A certificate is checked before it is used](#certificate-acceptance) shows what happens when the signature does not verify, a case the definition excludes
* *Class hiding* compares two distributions. Sample a uniform vector $V$ of $h>1$ nonidentity points. Given $V$, distinguish an independent vector with the same distribution from $[d]V$ for uniform nonzero $d$. These distributions are computationally indistinguishable exactly when DDH holds in the source group [@FHS14, def. 18 and prop. 1]. [Issuer hiding](#issuer-hiding) establishes the required distribution for an honest issuer’s public vector
* Step 1 of $\mathsf{Sig.Verify}$ is their message and signature space: no identity among the $M_i$, and $Y_1$ not the identity

### Bit commitments {#bit-commitments}

The Pedersen commitments [@Ped91, sec. 3] use bases $G_1$ and $H$ in $\mathbb{G}_1$. Hashing to the curve gives a system-wide $H$ independent of issuer keys, with unknown discrete log relative to $G_1$. Each suite fixes the derivation ([BN254](#bn254), [BLS12-381](#bls12-381)).

**$\mathsf{Commit}(\mathsf{bit}; t) \to Q$**, for $\mathsf{bit} \in \{0, 1\}$ and randomness $t \in \mathbb{Z}_q$

1. $Q = [\mathsf{bit}]G_1 + [t]H$

Perfectly hiding; binding under discrete log in $\mathbb{G}_1$

### Two hashes {#hashes}

* $H_\rho : \mathbb{G}_T \to \mathbb{Z}_q^\times$, treated as a random oracle [@BR93]
* $\mathsf{KDF}(K) \to \mathsf{key}$, from a point of $\mathbb{G}_T$ to a key; also a random oracle

A broadcast encapsulates a key and carries no payload. In an honest broadcast, addressed members derive the sender’s $\mathsf{key}$. [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy) gives the outsider secrecy claim. Only the KDF output serves as a key because anyone with the issuer public key can test a candidate $K$ ([The derived point can be checked](#derived-point-test)).

The suite identifier binds the curve, policy and id length. Appending `/H`, `/H_rho`, or `/KDF` separates the derivation of the commitment base, blinder and exported key, respectively. The blinder and key hashes are independent random oracles on the encoding of $K$ specified in [Pairing Instantiation and Interoperability](#interoperability).

### The sender's proof {#sender-proof}

The subtree proof combines equal-exponent and representation proofs with a three-way OR per id bit [@CDS94, thm. 8], then applies Fiat–Shamir [@BS23, secs. 19.5.1, 19.5.2, 19.7.2 and 20.3.3]. The relations express knowledge of preimages under group homomorphisms [@Maurer09; @BS23, sec. 19.5.4]. The public bases lie in $\mathbb G_2$ for the ciphertext and $\mathbb G_1$ for the bit commitments. Both groups have order $q$, so a scalar shared across groups takes one response.

Write the algebraic part of the public statement as
$$\mathsf{stmt} = (\mathsf{pk}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P}, Q_1, \dots, Q_\ell, S)$$
where $\mathsf{pk}$ supplies the bases for relations (a)–(e) of [Checking a broadcast](#broadcast-verification). The proof takes the pair $(\mathsf{stmt},M)$, where $M$ is an application-supplied byte string, empty by default. The challenge hash binds the entire pair, the strong form of the transform in [@BPW16], uses the suite identifier followed by `/proof`, and ranges over the whole scalar field.

* $\mathsf{Prove}((\mathsf{stmt},M), \text{witness}) \to \pi$
* $\mathsf{Verify}((\mathsf{stmt},M), \pi) \to \mathsf{ok}$ or $\bot$

The sender uses $\mathsf{mpk}'$ as the first component. A checking arbitrator reads it from the broadcast. A member reconstructs it locally ([Receive, and check](#receive)). The statement excludes $\sigma'$, so a relay can omit the certificate from deliveries ([Broadcast costs](#cost)), and anyone can re-randomise it without changing $\pi$.

In [Subtree proof transcript](#subtree-transcript), the verifier reconstructs the first messages from the root challenge and responses. In the classical programmable random-oracle model, the simulator programs a proof at a fresh hash input. Two accepting transcripts at the same input with distinct root challenges permit extraction. [Restriction soundness](#restriction-soundness) accounts for issuance queries on both runs. The subtree proof contains $9\ell+8$ field elements.

## Construction {#construction}

### Setup, certification, issuance {#issuance}

**$\mathsf{ArbSetup}(\ell) \to (\mathsf{ask}, \mathsf{apk})$**

1. $(\mathsf{ask}, \mathsf{apk}) = \mathsf{Sig.KeyGen}(2n + 5)$

**$\mathsf{IssuerSetup}(\ell) \to (\mathsf{mpk}, \mathsf{msk})$**

1. $(\mathsf{mpk}, \mathsf{msk}) = \mathsf{Setup}(n)$

**$\mathsf{Certify}(\mathsf{ask}, \mathsf{mpk}) \to \sigma$**

1. $\sigma = \mathsf{Sig.Sign}(\mathsf{ask}, \mathsf{mpk})$

Here $\mathsf{mpk}$ is read as its vector of $2n + 5$ elements of $\mathbb{G}_2$, in the order $A_1, A_2$, $U_1, U_2$, $W_{1,1}, W_{1,2}, \dots, W_{n,1}, W_{n,2}$, $T$.

The arbitrator certifies a public key, not a party. Anyone may present $\mathsf{mpk}$, and which keys the arbitrator admits is its own policy, outside the scheme. The issuer takes no part

**$\mathsf{Issue}(\mathsf{msk}, \vec{b}) \to \mathsf{sk}$**, for an id $\vec{b} \in \{0,1\}^\ell$

1. $\vec{y} = (b_1, \dots, b_\ell, 1)$
2. $\mathsf{sk} = \mathsf{KeyGen}(\mathsf{msk}, \vec{y})$

The issuer builds $\vec{y}$ from the id itself and never accepts a vector from a member. So every key vector it issues is $\ell$ bits followed by 1, which [Correctness](#correctness) depends on

**$\mathsf{AcceptKey}(\mathsf{mpk}, \mathsf{sk}, \vec{b}) \to \mathsf{ok}$ or $\bot$**, run by the member on receipt, for their own id $\vec{b}$

1. If $\vec{y} \ne (b_1, \dots, b_\ell, 1)$: output $\bot$
2. Output $\mathsf{KeyVerify}(\mathsf{mpk}, \mathsf{sk})$

The member discards the key on $\bot$

**$\mathsf{AcceptCertificate}(\mathsf{apk}, \mathsf{mpk}, \sigma) \to \mathsf{ok}$ or $\bot$**, run by a member once for each certificate, before sending under it

1. Output $\mathsf{Sig.Verify}(\mathsf{apk}, \mathsf{mpk}, \sigma)$

$\mathsf{mpk}$ is the issuer key the member accepted their own key against. $\mathsf{apk}$ is the key of the arbitrator they have chosen, and it has to be the key the other senders use. The member discards the certificate on $\bot$, wherever it came from ([A certificate is checked before it is used](#certificate-acceptance))

### Encoding a subtree {#subtree-encoding}

**$\mathsf{Encode}(\vec{b}, j) \to \vec{x}$**, for the sender's id $\vec{b}$ and a depth $j \in \{0, \dots, \ell\}$

1. $x_i = 1 - 2b_i$ for $i \le j$, which pins bit $i$ to the sender's bit
2. $x_i = 0$ for $i > j$, which is "don't care"
3. $x_n = \#\{ i \le j : b_i = 1 \}$
4. $\vec{x} = (x_1, \dots, x_\ell, x_n)$

For a receiver whose key vector is $\vec{y} = (y_1, \dots, y_\ell, 1)$, with $y_1, \dots, y_\ell$ the bits of their id:
$$\langle \vec{x}, \vec{y} \rangle = \#\{ i \le j : y_i \ne b_i \}$$
For the example in [Problem and setting](#setting), $\vec{x}=(-1,1,0,0,1)$. Its inner product with $(1,0,0,0,1)$ is zero and with $(1,1,0,0,1)$ is one. In general, the count is zero iff the receiver shares the sender's first $j$ bits. The count is at most $\ell$, and $\ell < q$, so it cannot wrap round to zero in $\mathbb{Z}_q$

In the subtree *counting table*, a pinned bit contributes one to the inner product exactly when the receiver’s bit $y_i$ differs from the pinned value. An unpinned bit contributes zero ([Correctness](#correctness)).
$$\begin{array}{@{}lccc@{}}
\text{Choice at }i & x_i & \text{Added to }x_n & \text{Contribution} \\
\hline
\text{Pin to 0}    &  1 & 0 & y_i \\
\text{Pin to 1}    & -1 & 1 & 1-y_i \\
\text{Don’t care}  &  0 & 0 & 0
\end{array}$$

### Broadcast {#broadcast}

**$\mathsf{Broadcast}(\mathsf{mpk}, \sigma, \mathsf{sk}, j, M) \to (\beta, \mathsf{key})$ or $\bot$**, for the sender's issuer key $\mathsf{mpk}$, an optional certificate $\sigma$ that the sender has accepted with $\mathsf{AcceptCertificate}$, the sender's key $\mathsf{sk} = (\vec{y}, \vec{K}_0, \vec{K}_1)$, and a depth $j$

1. **Encode**
   * Check that $\vec y$ consists of $\ell$ bits followed by 1. Reject a malformed sender credential before constructing the broadcast.
   * $\vec{b} = (y_1, \dots, y_\ell)$
   * $\vec{x} = \mathsf{Encode}(\vec{b}, j)$
2. **Derive**
   * $z \xleftarrow{\$} \mathbb{Z}_q^\times$
   * $K = e(G_1, T)^z$
   * $\rho = H_\rho(K)$ and $\mathsf{key}=\mathsf{KDF}(K)$
3. **Re-randomise the issuer**
   * With a certificate, compute $(\mathsf{mpk}', \sigma') = \mathsf{Sig.Adapt}(\mathsf{mpk}, \sigma, \rho)$.
   * Without a certificate, compute $\mathsf{mpk}'=[\rho]\mathsf{mpk}$.
4. **Encrypt**
   * $s = z / \rho$
   * $\vec{C}_0 = [s]\vec{A}'$
   * $\vec{C}_i = [s]([x_i]\vec{U}' + \vec{W}_i')$ for $i = 1, \dots, n$
   * $\mathsf{ct} = (\vec{C}_0, \vec{C}_1, \dots, \vec{C}_n)$
5. **Blind the key**
   * $\vec{d}_0, \vec{d}_1, \vec{\mu} \xleftarrow{\$} \mathbb{Z}_q^2$
   * $t_i \xleftarrow{\$} \mathbb{Z}_q$ for $i = 1, \dots, \ell$
   * $\vec{K}_0' = \vec{K}_0 + [\vec{d}_0]G_1$
   * $\vec{P} = \sum_{i \le \ell} [b_i]\vec{W}_i' + ([\mu_1]A_1',\; [\mu_2]A_1')$
   * $Q_i = [b_i]G_1 + [t_i]H$ for $i = 1, \dots, \ell$
   * $\vec{K}_1' = \vec{K}_1 + [\vec{d}_1]G_1 + ([\mu_1]K'_{0,1} + [\mu_2]K'_{0,2},\; 0)$
   * $S = \vec{d}_1 \cdot \vec{A}' - \sum_{i \le n} [y_i](\vec{d}_0 \cdot \vec{W}_i')$
   * $\vec{f} = (d_{1,1} + \langle \vec{d}_0, \vec{\mu} \rangle,\; d_{1,2})$
   * $\vec{g} = -\vec{d}_0$
6. **Prove**
   * $\begin{aligned}[t]&\mathsf{stmt} = (\mathsf{mpk'}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P},\\ &\qquad Q_1, \dots, Q_\ell, S)\end{aligned}$
   * $\begin{aligned}[t]&\pi = \mathsf{Prove}\big((\mathsf{stmt},M),\\ &\qquad (s, \vec{\mu}, b_1, \dots, b_\ell, t_1, \dots, t_\ell, \vec{f}, \vec{g})\big)\end{aligned}$
7. **Output**
   * For a checking arbitrator, transmit the certified form
     $\begin{aligned}[t]&\beta = (\mathsf{mpk}', \sigma', \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P},\\ &\qquad Q_1, \dots, Q_\ell, S, \pi)\end{aligned}$
   * For direct delivery or a forwarding relay, transmit the member form of [Broadcast costs](#cost), containing $A'_1$ and the fields from $\mathsf{ct}$ through $\pi$. This form needs no certificate.
   * Return $\mathsf{key}$ locally.

A sender can pause after step 5. It holds $\mathsf{KDF}(K)$ and the private witness, so the application can encrypt its message and supply the resulting bytes as the tag $M$ in step 6. This is the order of a Tag-KEM [@AGKS05]: the key first, then an encapsulation completed over the encrypted message. Finish the broadcast once. The application conveys $M$ separately to each verifier. Proving and verifying each hash its $|M|$ bytes once in the main challenge. The tag adds no field to $\beta$.

Matching recipients derive $\rho$ from $K$. Transmitting $\rho$ would reveal the issuer key as $[\rho^{-1}]\mathsf{mpk}'$. Since $s=z/\rho$, encrypting under $\mathsf{mpk}'$ with $s$ gives the same ciphertext as encrypting under $\mathsf{mpk}$ with $z$, hence the same $K$.

Checks (V2) and (d) use the id bits only through their sum against the bases $\vec{W}_i'$ in $\mathbb{G}_2$. The branches in (e) need individual commitments $Q_i$, which take half the space in $\mathbb{G}_1$. Relation (b) binds both representations to the same bits. The vectors $\vec{f},\vec{g}$ witness the representation of $S$ in (c).

Honest encoding supplies a satisfying witness. A prover that skips the witness check can emit a transcript for an invalid statement. The verifier requires (V0), (V2) and (V3) ([Checking a broadcast](#broadcast-verification)).

### Checking a broadcast {#broadcast-verification}

The arbitrator and each member who passes the receiver filter run $\mathsf{Check}$ using their respective $\mathsf{pk}$ ([Receive, and check](#receive)). It has the shape of $\mathsf{mpk}$, with components $\vec{A}'$, $\vec{U}'$, $\vec{W}_i'$ and $T'$.

**$\mathsf{Check}(\mathsf{pk}, \beta,M) \to \mathsf{ok}$ or $\bot$**

1. **(V0)** If $C_{0,1}$ is the identity: output $\bot$
2. **(V2)** If $e(\vec{K}_1', \vec{A}') \cdot e(-G_1,\; T' + S) \cdot e\big({-\vec{K}_0'},\; \vec{W}_n' + \vec{P}\big) \ne 1$: output $\bot$
3. $\mathsf{stmt} = (\mathsf{pk}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P}, \qquad Q_1, \dots, Q_\ell, S)$
4. **(V3)** If $\mathsf{Verify}((\mathsf{stmt},M), \pi) = \bot$: output $\bot$
5. Output $\mathsf{ok}$

**$\mathsf{ArbCheck}(\mathsf{apk}, \beta,M) \to \mathsf{ok}$ or $\bot$**

1. **(V1)** If the certificate is absent or $\mathsf{Sig.Verify}(\mathsf{apk}, \mathsf{mpk}', \sigma') = \bot$: output $\bot$
2. Output $\mathsf{Check}(\mathsf{mpk}', \beta,M)$

$\pi$ is a proof of knowledge of a witness $(s, \vec{\mu}, b_1, \dots, b_\ell, t_1, \dots, t_\ell, \vec{f}, \vec{g})$ for all of the following, with every element taken from $\mathsf{stmt}$.

* **(a)** One scalar $s$ binds the ciphertext coordinates. The freshness condition in [Restriction soundness](#restriction-soundness) permits forwarding an existing statement.
  * $\vec{C}_0 = [s]\vec{A}'$
* **(b)** The commitments open, in both groups to the same bits
  * $\vec{P} = \sum_{i \le \ell} [b_i]\vec{W}_i' + ([\mu_1]A_1',\; [\mu_2]A_1')$
  * $Q_i = [b_i]G_1 + [t_i]H$ for $i = 1, \dots, \ell$
* **(c)** $S$ has a known representation that does not involve $T'$. Without this, anyone can choose $\vec{K}_0'$ and $\vec{K}_1'$ and solve (V2) for $S$, and that $S$ contains $-T'$. With it, the blinded key minus known shifts is a key for the committed vector ([Restriction soundness](#restriction-soundness), step 5)
  * $S = \vec{f} \cdot \vec{A}' + \vec{g} \cdot (\vec{W}_n' + \vec{P})$
* **(d)** "I am a recipient". This fixes $x_n$; correct weights with a wrong $x_n$ would flip who matches
  * $\sum_{i \le \ell} [b_i]\vec{C}_i + \vec{C}_n = [s]\big(\vec{W}_n' + \vec{P}\big) - ([\mu_1]C_{0,1},\; [\mu_2]C_{0,1})$
* **(e)** The target is a subtree on the sender's path. At each id bit $i$, one of the following branches must hold. A pinned bit equals the sender's bit. In the unpinned branch the second equation applies only when $i<\ell$, forcing the next id bit to be unpinned as well.
  $$\begin{array}{@{}lll@{}}
  \text{Pin to 0} & \vec{C}_i = [s](\vec{W}_i' + \vec{U}') & Q_i = [t_i]H \\
  \text{Pin to 1} & \vec{C}_i = [s](\vec{W}_i' - \vec{U}') & Q_i - G_1 = [t_i]H \\
  \text{Don't care} & \vec{C}_i = [s]\vec{W}_i' & \vec{C}_{i+1} = [s]\vec{W}_{i+1}'
  \end{array}$$

**Notes on the statements.** The weights in (e) are $\pm 1$ on the public base $\vec{U}'$, so a sender has nothing to choose.

* The last id bit has no next id bit. The constant coordinate $\vec{C}_n$ is never a don't-care and is fixed by (d) alone
* The four bases in (c) give the representation needed to extract a key in step 5 of [Restriction soundness](#restriction-soundness)
* Statement (d) is linear in the witness only because $\vec{P}$ is a public element: $[s]\vec{P}$ stands in for the products $s\,b_i$. A statement about some of the coordinates therefore needs a $\vec{P}$ for exactly those coordinates ([An issuer policy and a sender policy together (modelled)](#channels))

### Receive, and check {#receive}

**$\mathsf{Receive}(\mathsf{mpk}, \mathsf{sk}, \beta,M) \to \mathsf{key}$ or $\bot$**, for the member's own issuer's $\mathsf{mpk}$ and their key $\mathsf{sk}$

1. **Trial-decrypt**
   * $\hat{K} = \mathsf{Dec}(\mathsf{sk}, \mathsf{ct})$
2. **Is it for me?**
   * $\rho = H_\rho(\hat{K})$
   * If $[\rho]A_1 \ne A_1'$: output $\bot$
3. **Recompute the public key**
   * $\mathsf{pk} = [\rho]\mathsf{mpk}$
4. **Check**
   * If $\mathsf{Check}(\mathsf{pk}, \beta,M) = \bot$: output $\bot$
5. **Output**
   * $\mathsf{key} = \mathsf{KDF}(\hat{K})$

**Filter.** Step 2 compares one point at a cost of one exponentiation in $\mathbb{G}_2$. A member reads only $A_1'$ from the transmitted issuer key and skips the certificate and (V1). Altering $A_1'$ can suppress delivery. [Correctness](#correctness) bounds false matches for honest broadcasts under the member’s issuer. The member may run (V0) before trial decryption to save the pairings on failure. Rejecting under a key the broadcast was not made for is what robustness asks of an encryption scheme [@ABN08]: [Correctness](#correctness) bounds a false match for honest broadcasts, the weak form, and [Acceptance outside the encoded target](#receiver-game) for chosen ones, the strong form.

**Acceptance.** On a hit, the member verifies the statement against $[H_\rho(\hat K)]\mathsf{mpk}$ reconstructed from its own issuer key ([The sender's proof](#sender-proof), [The certificate is the arbitrator's, not the members'](#local-verification)). Under [Restriction soundness](#restriction-soundness), acceptance of a fresh pair places the target on the path of a member key held by its originator. [Correctness](#correctness) treats key recovery separately.

**Local rejection.** The member can distinguish a filter miss from a failed (V0), (V2) or (V3) check. Neither identifies the originator. Decoding a malformed field also returns $\bot$ ([Subtree wire format and decoding](#wire-objects)). The privacy games exclude receiver feedback. [Receiver acceptance with feedback](#receiver-feedback) bounds false acceptance given earlier decisions, including the distinction between a miss and a failed check.

### Gauges: showing reach and origin {#gauges}

Acceptance tells a recipient that a member under its issuer sent the broadcast and that the recipient's leaf is addressed. A *gauge* is a short proof, made by the sender about its own broadcast, that shows more. A *reach* gauge bounds the target depth $j$. An *origin* gauge shows a prefix of the sender's leaf. Level $k$ of the tree, seen from a recipient, is the group of leaves that share its first $k$ bits: level 0 is everyone under the issuer and level $\ell$ is one leaf.

| Attached | A recipient learns | What it costs the sender | Bytes |
|--------------|-------------------------------|--------------------|-------|
| Nothing | A member under my issuer sent this, and I can read it | Nothing | 0 |
| A tag $M$ | The broadcast's originator bound these exact bytes | Recipients can show that to others | 0 in $\beta$; $M$ travels beside it |
| Reach: no wider than level $k$ | $j \ge k$: the audience, and so the sender, is inside my level-$k$ group | Anonymity outside that group | 67 |
| Reach: at least as wide as level $k$ | $j \le k$: my whole level-$k$ group is addressed | Nothing about itself | 67 |
| Origin, to level $k$ | The first $k$ bits of the sender's leaf | Anonymity outside that prefix | $35 + \lceil k/8 \rceil$ |

Sizes are record bytes with 32-byte scalars ([Subtree wire format and decoding](#wire-objects)). Both reach gauges at one level give the exact target: 134 bytes at an interior depth, 67 at the root or a leaf, where one bound is automatic, and none when $\ell = 0$. A sender may show less than the truth: sending to depth 3 while showing only "no wider than level 1" leaves it anonymous within level 1. It cannot show more, because a false gauge does not verify. Reach and origin are separate: a sender can address the root and still show that its leaf has prefix $00$.

**$\mathsf{Gauge.Reach}(\mathsf{stmt}, s, i, x) \to \gamma$**, for the statement of a broadcast, its encryption scalar $s$, a coordinate $1 \le i \le \ell$ and a coefficient $x \in \{1, -1, 0\}$

1. $\vec{B} = [x]\vec{U}' + \vec{W}_i'$
2. $r \xleftarrow{\$} \mathbb{Z}_q$
3. $\vec{R}_0 = [r]\vec{A}'$
4. $\vec{R}_1 = [r]\vec{B}$
5. $c = H_{\mathsf{gauge}}(\kappa, i, x, \mathsf{stmt}, \vec{R}_0, \vec{R}_1)$
6. $z = r + c\,s$
7. $\gamma = (c, z)$

**$\mathsf{Gauge.CheckReach}(\mathsf{stmt}, i, x, \gamma) \to \mathsf{ok}$ or $\bot$**

1. $\vec{B} = [x]\vec{U}' + \vec{W}_i'$
2. $\vec{R}_0 = [z]\vec{A}' - [c]\vec{C}_0$
3. $\vec{R}_1 = [z]\vec{B} - [c]\vec{C}_i$
4. If $c \ne H_{\mathsf{gauge}}(\kappa, i, x, \mathsf{stmt}, \vec{R}_0, \vec{R}_1)$: output $\bot$
5. Output $\mathsf{ok}$

This is an equal-exponent proof that $\vec{C}_0 = [s]\vec{A}'$ and $\vec{C}_i = [s]\vec{B}$, so that coordinate $i$ of the ciphertext has coefficient $x$. $H_{\mathsf{gauge}}$ hashes to the whole scalar field under its own label ([Subtree wire format and decoding](#wire-objects)). Its first input $\kappa$ is the kind of statement, `no wider` when $x = \pm 1$ and `at least as wide` when $x = 0$, so it is determined by $x$. The two reach statements are

* **No wider than level $k$**, for $1 \le k \le \ell$: $i = k$ and $x = 1 - 2b_k$, so id bit $k$ is pinned. A recipient checks with its own bit $b_k$, which inside the target equals the sender's
* **At least as wide as level $k$**, for $0 \le k < \ell$: $i = k + 1$ and $x = 0$, so id bit $k + 1$ is a don't-care

One coordinate is enough because relation (e) makes the pinned bits a prefix ([Checking a broadcast](#broadcast-verification)). At $k = 0$ the first statement is automatic, and at $k = \ell$ the second is.

**$\mathsf{Gauge.Origin}(k) \to \gamma$**, by the sender, for $1 \le k \le \ell$ with $2^k \le q$

1. $T = \sum_{i \le k} 2^{k-i}\, t_i$, from the commitment randomness $t_i$ of step 5 of $\mathsf{Broadcast}$
2. $\gamma = (b_1, \dots, b_k, T)$

**$\mathsf{Gauge.CheckOrigin}(\mathsf{stmt}, \gamma) \to \mathsf{ok}$ or $\bot$**

1. If $\mathsf{stmt}$ does not have $\ell$ commitments, or $\gamma$ does not hold $k$ bits and one scalar for one $1 \le k \le \ell$ with $2^k \le q$, or some $b_i \notin \{0, 1\}$: output $\bot$
2. $m = \sum_{i \le k} 2^{k-i}\, b_i$
3. If $\sum_{i \le k} [2^{k-i}]Q_i \ne [m]G_1 + [T]H$: output $\bot$
4. Output $\mathsf{ok}$

An origin gauge opens one combination of the commitments, to the prefix read as a binary number $m$ with its first bit most significant. Since $2^k \le q$, different prefixes give different scalars. Both suites have $q > 2^{253}$, and the implementation accepts $k \le 253$. The weights are fixed, so the check uses no hash and the record holds one scalar at every level. At level one, $T_1=t_1$ opens the first commitment. Gauges at adjacent levels also give $t_k=T_k-2T_{k-1}$ for the bit already disclosed at $k$. An opening at an undisclosed level still requires its own scalar.

A reach gauge needs four full-scalar multiplications in $\mathbb G_2$ to generate its first messages and eight to reconstruct them on verification. Forming $\vec B$ uses the public coefficient $0$ or $\pm1$. Each challenge hashes the statement, whose length grows with $\ell$. An origin gauge costs the sender $k-1$ doublings and additions in $\mathbb Z_q$. Verifying it takes $k-1$ doublings and additions in $\mathbb G_1$, one full-scalar multiplication by $T$ and one multiplication by the $k$-bit number $m$. Neither gauge adds a pairing.

The commitments combined are the $Q_i$ of the statement the recipient accepted, which the sender's proof ties to the credential it used.

**Where a gauge travels.** A recipient checks a gauge against the statement it verified in $\mathsf{Receive}$, with its own $\mathsf{pk}$. A gauge that verifies is true of that broadcast wherever its bytes came from. To know also that the sender chose to show it with a particular message, the gauge is carried inside the application's encrypted message, and that message is the tag $M$. The gauge hash leaves $M$ out, since the gauge is part of it. Carried this way a gauge is hidden from outsiders and relays. The issuer can recover every broadcast key under its public key and so can read it, the length of the envelope shows which gauges it may hold, and a recipient can pass a gauge on. The bounds a reach gauge gives are on the encoded subtree. What it proves, and what a recipient who passes it on reveals, are in [What a gauge proves and what it reveals](#gauge-security).

### Certificates in a deployment {#certificate-flow}

The issuer takes no part in certification. A sender chooses a checking arbitrator and verifies the certificate on its issuer key under the same $\mathsf{apk}$ as the other candidate senders. Receiving needs no certificate in any deployment.

After accepting a certificate, the sender adapts it locally with fresh randomness for each broadcast. Sending requires one outgoing message, no reply and no per-member session at the arbitrator.

A certificate is public and can be cached or shared. Separately obtained valid certificates on the same issuer key under the same $\mathsf{apk}$ have the same distribution after adaptation ([Adversarial certification](#chosen-arbitrator)). Requesting a certificate can associate the requester with an issuer. Using a published certificate or another member’s copy avoids that request.


| Step | Who | How often | Interaction |
|---|---|---|---|
| Publish $\mathsf{apk}$ | Arbitrator | Once | — |
| $\mathsf{Certify}$ an issuer key | Arbitrator, for whoever presents the key | On request | One request |
| $\mathsf{AcceptCertificate}$ | Each member who will send | Once per certificate | None |
| $\mathsf{Broadcast}$, adapting $\sigma$ to $\sigma'$ | Sender | Every broadcast | None, beyond transmitting $\beta$ |
| $\mathsf{ArbCheck}$, then forward the member form | Arbitrator | Every broadcast | None |
| $\mathsf{Receive}$ | Each member | Every broadcast | None |

### Cost, for $\ell$ id bits {#cost}

| Operation or object | Cost |
|-------------------------------|-----------------------------------------------------------------|
| Broadcast before $\pi$ | $4\ell + 16$ elements of $\mathbb{G}_2$ and $\ell + 5$ of $\mathbb{G}_1$. In $\mathbb{G}_2$: $\mathsf{mpk}'$ is $2\ell + 7$, the ciphertext $2\ell + 4$, and $\sigma'$, $\vec{P}$, $S$ are 5 |
| $\pi$ | $9\ell+8$ scalars for the subtree transcript ([The sender's proof](#sender-proof)) |
| Arbitrator, every broadcast | $2\ell+15$ pairing terms, of which (V1) is $2\ell+10$, plus verification of $\pi$ |
| Verify $\pi$, direct evaluation ($\ell\ge1$) | $7\ell$ scalar multiplications in $\mathbb G_1$, $26\ell+15$ in $\mathbb G_2$, and no pairings |
| Receiver, every broadcast | 4 pairing terms and a sum over the ciphertext for $\mathsf{Dec}$, then 1 exponentiation in $\mathbb{G}_2$ for the test against $A_1'$ |
| Receiver, after a filter hit | $2\ell + 6$ more exponentiations in $\mathbb{G}_2$ for $\mathsf{pk}$, 5 pairing terms for (V2), and $\pi$ |
| Sender, once per certificate | $2\ell+10$ pairing terms for $\mathsf{AcceptCertificate}$, the computation of (V1) |
| Issuer, per key | 4 exponentiations in $\mathbb{G}_1$ |
| Issuer, setup | $2\ell+7$ exponentiations in $\mathbb G_2$ per setup attempt that reaches the public-vector test |

The table counts operations on validated group elements. Starting from a correctly sized delivery on bytes, the member also validates $2\ell+4$ ciphertext points in $\mathbb G_2$ before trial decryption, including on a miss. After a filter hit, validating the suffix adds $\ell+4$ points in $\mathbb G_1$, three in $\mathbb G_2$ and $9\ell+8$ scalar range checks. Each point must belong to the prime-order subgroup [@BCMNPZ15]; faster tests than a multiplication by the group order exist for both curves [@Bowe19; @Scott21; @DLZZ22]. For BN254 $\mathbb G_1$ the curve has cofactor one, so the curve check establishes membership. The first coordinate is compared in its canonical encoding and incurs no separate subgroup check. [Subtree wire format and decoding](#wire-objects) gives the decoding order.

**Pairing products.** Trial decryption produces one four-term product. Verifiers test each product against the identity: (V2) uses one five-term product and $\mathsf{Sig.Verify}$ uses two products, with $2\ell+8$ and two terms respectively. Every trial encodes its result for $H_\rho$, including a miss. The same bytes serve the KDF.

Separate mcl measurements on BN254 put a Miller loop and a final exponentiation at about half the cost of a pairing each. Sharing only the final exponentiation therefore gives estimated speedups for the pairing work of $1.6\times$ in trial decryption and $1.9\times$ in certificate verification at 16 id bits, relative to evaluating each pairing separately. These estimates exclude further savings from a joint Miller loop.

A checking arbitrator receives the certified broadcast. In all three deployments the member needs only $(A'_1,\mathsf{ct},\vec K'_0,\vec K'_1,\vec P,Q_1,\ldots,Q_\ell,S,\pi)$. A direct sender or a relay can transmit this form. Before the proof it contains $2\ell+8$ elements of $\mathbb G_2$ and $\ell+4$ of $\mathbb G_1$. The byte counts include compressed points and 32-byte proof scalars. The application tag travels separately. Gauges, application encryption and transport framing add to these totals when used.

At 16 id bits the BN254 proof occupies 4,864 bytes. The certified broadcast is 10,656 bytes and the member form is 8,064 bytes. [Subtree proof transcript](#subtree-transcript) counts the operations for direct verification.

| Curve and form | Before proof (bytes) | With proof (bytes) |
|---|---:|---:|
| BN254, certified | $288\ell+1184$ | $576\ell+1440$ |
| BN254, member | $160\ell+640$ | $448\ell+896$ |
| BLS12-381, certified | $432\ell+1776$ | $720\ell+2032$ |
| BLS12-381, member | $240\ell+960$ | $528\ell+1216$ |


:::

\newpage

## Security claims and proofs {#security}

All games below use typed prime-order groups in one fixed suite. Target and issuer comparisons use an empty or identical public tag unless they include the application envelope of [What a gauge proves and what it reveals](#gauge-security). In the exported-key game the adversary chooses the tag after seeing the header and candidate key. Honest issuers follow the setup rejection rules and issue bit credentials with fresh independent randomness.

* **Base weak attribute hiding.** The adversary chooses one adaptive challenge and obtains up to $m$ keys that miss both attributes. The reduction uses DDH in both source groups (SXDH) and the stated setup and sampling conditions ([The modified CGW base scheme](#cgw-transfer)).
* **Subtree sender proof.** A classical programmable proof oracle permits simulation at fresh inputs and extraction from distinct challenges at the same input. Extraction uses a nonzero first base and commitment binding for consistent pinned openings ([Subtree proof transcript](#subtree-transcript)).
* **Honest correctness.** The base decryption identity and $\ell<q$ give exact point recovery on a prefix match. Completeness gives proof acceptance, and the arbitrator requires a valid certificate. A random $H_\rho$ bounds accidental filter hits on a miss ([Correctness](#correctness)).
* **Originator authorization.** For a fresh pair of statement and tag in an honest issuer class, the member and arbitrator games use base message hiding, two-run extraction with adaptive simulation, binding under discrete log and a nonwrapping mismatch count. Acceptance outside the certified classes additionally requires a certificate forgery ([Restriction soundness](#restriction-soundness)).
* **Message binding.** Even with the issuer secret and encapsulated key, rebinding an honest header to different bytes requires extracting its ephemeral scalar in $\mathbb G_2$ ([Binding a message to an honest broadcast](#message-binding)).
* **Off-target acceptance.** For one excluded leaf whose credential stays secret, the bound covers up to $F$ earlier binary or three-outcome replies. It uses honest-sender simulation in the respective environment, the hidden issuance scalar, $\ell<q$ and a random $H_\rho$ ([Acceptance outside the encoded target](#receiver-game), [Receiver acceptance with feedback](#receiver-feedback)).
* **Sender anonymity.** Two eligible senders under the same issuer and target remain indistinguishable given prechallenge auxiliary information. Their masked fields have the same distribution, and the proof is zero knowledge for the complete statement ([Sender anonymity](#sender-anonymity)).
* **Outsider target hiding.** When every disclosed credential misses both challenge targets, hiding follows from base weak attribute hiding and simulation of the subtree sender fields and proof ([Hidden target, key secrecy, and the derived point](#target-and-key-secrecy)).
* **Exported-key secrecy and raw-point recovery.** Distinguishing the exported key from random and recovering the raw point are separate outsider games. Both use base message hiding, sender simulation and independent random oracles for blinding and key derivation ([Hidden target, key secrecy, and the derived point](#target-and-key-secrecy)).
* **Issuer hiding.** The adversary holds neither issuer secret nor a credential from either honest issuer. Both use one certification key, and chosen certificates must pass $\mathsf{AcceptCertificate}$ before the challenge. The proof uses base message hiding, sender simulation, oracle decoupling, DDH in $\mathbb G_2$ and signature adaptation and validity. Different targets also require outsider target hiding ([Issuer hiding](#issuer-hiding), [Adversarial certification](#chosen-arbitrator)).
* **Sequential privacy.** The outsider may make up to $k$ target, exported-key or issuer challenges, including issuer-linkage challenges. The corresponding simulated-header transitions use globally admissible disclosures, shared oracles, fresh coins and adaptive batch proof simulation ([Several challenge broadcasts](#several-broadcasts)).
* **Recipient target privacy.** For a fixed sender, the coalition has equal read outcomes on both targets and includes at least one common recipient. The proof uses SXDH, the base hybrids, nonwrapping counts and policy-specific sender-field and proof simulation. For adaptively nominated targets it also uses a path preserving read outcomes ([Scope of the policy extensions](#policy-scope)).

::: columns

### Correctness {#correctness}

**Lemma (honest correctness).** Fix an honest certified issuer, two honestly issued credentials, and a broadcast to a prefix of the sender's leaf. Assume $\ell<q$ and perfect completeness of the proof for [Checking a broadcast](#broadcast-verification). In a checking deployment the arbitrator accepts the certified form. A receiver under that issuer derives the sender's point $K$ exactly when its leaf shares the prefix. Every matching receiver accepts and outputs the sender's key. For a nonmatching receiver with keys, target and encryption randomness fixed independently of $H_\rho$, the probability of passing the filter is $1/(q-1)$ in the random-oracle model.

**Proof.** The honest witness satisfies (a)–(e). Equation (V2) follows from (KeyEq) by the blinding operations, (V0) follows from $z\ne0$ and $A_1\ne0$, and the adapted certificate verifies. For decryption, the ciphertext under the original public key has scalar $z$. By [Base layer](#base-scheme), the ratio $\hat K/K$ is the pairing generator raised to $-zr(\vec a^\top u\vec v)t$, where $t$ counts the mismatched prefix bits. The three factors multiplying $t$ are nonzero, and $0\le t\le\ell<q$. Thus $\hat K=K$ exactly when $t=0$. A matching receiver reconstructs the same verification key and the same KDF input as the sender. Otherwise the filter passes exactly when $H_\rho(\hat K)=H_\rho(K)$ because $A_1$ has order $q$. The two fixed inputs are distinct, so their independent uniform nonzero outputs coincide with the stated probability. On that event the receiver verifies the honest statement and outputs $\mathsf{KDF}(\hat K)$.

**The counting lemma.** Conditional on the membership and shape conclusions of [Restriction soundness](#restriction-soundness), take a broadcast that $\mathsf{Check}$ accepts against a public key in the class of an honest issuer's $\mathsf{mpk}$, and any key vector $\vec{y}$ that issuer has issued. Then $\langle \vec{x}, \vec{y} \rangle$ is a sum of entries of the policy's counting table, one entry per coordinate. It is an integer between 0 and $\ell$, and it is zero only if every entry is zero.

This identifies which issued vectors are orthogonal to the encoded target. For an honest sender the identity follows directly from [Encoding a subtree](#subtree-encoding). For a malicious originator, receiver acceptance also depends on the verification key reconstructed from the trial decryption ([Restriction soundness](#restriction-soundness)).

The following checks enforce the counting lemma’s hypotheses.

| Ingredient | Enforced by | Where |
|------------------------------|------------------|------------------------------|
| Key coordinates are bits, and the last is 1 | The issuer | $\mathsf{Issue}$. Nobody else can check another member's key |
| A member's own key is for their own id | That member | $\mathsf{AcceptKey}$ |
| Each coefficient is a row of the table, and its sign follows the sender's own bit | The arbitrator, and each member who reads | Statement (e), tied to the key by (b) and (V2) |
| The constant is the sum of what the rows add | The arbitrator, and each member who reads | Statement (d) |
| The public key is the issuer's | Each member who reads | Their own $\mathsf{pk}$ ([Receive, and check](#receive), [The certificate is the arbitrator's, not the members'](#local-verification)) |
| The count does not wrap | The parameters | $\ell < q$ |

A nonbinary credential can satisfy the decryption condition for several distinct leaves. The counting lemma therefore assumes that the issuer restricts key coordinates to bits and sets the final coordinate to 1.

**Policy composition.** A coordinate block preserves the counting lemma if every table entry is 0 or 1 and the maximum total count across blocks is less than $q$. The sum vanishes exactly when every block count vanishes, so blocks compose by AND. Restricting key coordinates to bits makes each table finite and enumerable. [Broadcast radius set by the issuer (modelled)](#clearance) and [An issuer policy and a sender policy together (modelled)](#channels) give examples.

Freely chosen coefficients could cancel a mismatch elsewhere in the vector and invalidate this argument.

### Restriction soundness {#restriction-soundness}

**Games.** Fix one honest challenge issuer. Give the adversary the public parameters, the issuer public key and its certificate. A corruption query returns the credential of a named leaf, issuing it with fresh nonzero randomness on first use. Record its vector in $I$. An honest-broadcast query specifies a leaf, an authorized depth and a tag $M$, and returns the public broadcast. Record its verified pair $(\mathsf{stmt},M)$ in $L$. The adversary can interleave these queries, forward prior broadcasts, and choose its final output adaptively. The issuer secret and honest sender coins remain private. In the member game the adversary may also have the arbitrator's signing key. There is no feedback from honest receivers before the final output.

* In the arbitrator game run $\mathsf{ArbCheck}$ on the output. For the challenge-issuer claim require its wire public key to be a nonzero multiple of the specified issuer key. With several certified classes, accepting a class outside the certified list is a separate certificate-forgery event, bounded by the unforgeability of the certificate scheme, which is proved in the generic group model ([The arbitrator's certificate](#issuer-certificate)).
* In the member game the adversary designates an honest member of the challenge issuer and supplies the member-side broadcast. Run $\mathsf{Receive}$ with that member's credential. The first component of the verified statement is the public key that member reconstructs.

In either game a win requires acceptance, a verified pair outside $L$, and a ciphertext that does not encode an authorized prefix for any leaf in $I$ at the verification key used. This last condition includes malformed encodings. Formally an authorized encoding means that for some held leaf and depth the ciphertext equals the base ciphertext for their encoded vector and a nonzero scalar. These are mathematical winning conditions. Forwarding a logged pair, rerandomizing its certificate or supplying another proof of that same pair gives no win. The certificate and the proof bytes are outside the statement.

**Conditional proposition.** Under the adaptive base theorem, binding of the bit commitments, and the proof simulation and two-transcript extraction specified in [The sender's proof](#sender-proof), the probability of winning either game is negligible for polynomial query bounds. The member game needs no certificate assumption. Freshness here and below refers to the pair of algebraic statement and tag.

1. *Issuer class.* Work at the verified key. It is in the challenge issuer's class by the arbitrator game's condition or by the member's local reconstruction.
2. *Extraction.* Two accepting transcripts of the same fresh pair with the same first messages and different root challenges give the witnesses for (a)–(e), subject to the binding error detailed below. By (a) and (V0), $s\ne0$.
3. *Shape, conditional on membership.* Write $x_i\in\{-1,0,1\}$ for the coefficient selected by the extracted branch at position $i$. With $s\ne0$, $\vec U'\ne0$ and $q>2$, the three branch ciphertexts are distinct. A zero at $i<\ell$ forces zero at $i+1$, so the nonzero coefficients form a prefix. Once step 5 identifies the committed vector with an issued vector, every $b_i$ is a bit. The openings in (b) and in the pinned branches of (e) then give $x_i=1-2b_i$ on that prefix, except with the commitment-binding error.
4. *Constant.* Substitute (a) and (b) in (d). The terms in $\vec\mu$ cancel, giving $\sum_{i\le\ell}[b_i]\vec C_i+\vec C_n=[s](\vec W'_n+\sum_{i\le\ell}[b_i]\vec W'_i)$. Substituting the branch ciphertexts determines $\vec C_n=[s](\vec W'_n+[x_n]\vec U')$ with $x_n=-\sum_{i\le\ell} b_i x_i$. At each pinned position $-b_i(1-2b_i)=b_i$ for a bit, so $x_n$ counts the pinned ones. This proves the subtree encoding conditional on the membership conclusion.
5. *Membership.* Undo the blinding with the extracted values:
   * $\vec{y} = (b_1, \dots, b_\ell, 1)$
   * $\vec{K}_0 = \vec{K}_0' + [\vec{g}]G_1$
   * $\vec{K}_1 = \vec{K}_1' - [\vec{f}]G_1 - ([\mu_1]K_{0,1} + [\mu_2]K_{0,2},\; 0)$

   Then (V2) with (b) and (c) is exactly (KeyEq) for $(\vec{y}, \vec{K}_0, \vec{K}_1)$. Any triple satisfying (KeyEq) recovers the base mask for every $\vec{x}$ orthogonal to the extracted $\vec{y}$. This follows by substituting $\sum_i y_i\vec{C}_i=[z]\vec{W}_y$ into $\mathsf{Dec}$ for a base ciphertext of randomness $z$. Homogeneity of (KeyEq) makes the same identity valid for the issuer's original public key.

   Suppose the extracted vector differs from all $m$ queried key vectors $\vec{y}^{(j)}$. All end in 1, including the extracted vector, so it is nonparallel to each queried vector even if an extracted coordinate is not a bit. After extraction, sample $\vec{x}$ uniformly in $\vec{y}^{\perp}$ by sampling its first $n-1$ entries and solving for its last entry. For any one queried vector, its inner product with $\vec{x}$ is uniform in $\mathbb{Z}_q$, since its restriction to $\vec{y}^{\perp}$ is a nonzero linear form. Abort before requesting a challenge if any of these inner products is zero. The abort probability is at most $m/q$. Otherwise all queries are admissible and the extracted triple recovers the mask of a fresh challenge for $\vec{x}$. Dividing it out distinguishes two distinct base messages. This uses the full base attribute space; the challenge vector need not encode a subtree.

**Adaptive issuance in the reduction.** Simulate each honest broadcast without asking the base challenger for its sender's credential. Choose its encryption and certificate randomness normally, sample the masked fields and solve for $S$ as in [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy), then simulate the proof. Real and simulated histories differ by the adaptive proof-simulation error. Only credential disclosures require base issuance. Cache the disclosed key for each leaf within a run.

The extraction is a forking argument [@PS00] in the shape of the general forking lemma [@BN06, lemma 1], with the issuance queries of both runs counted. Let $Q\ge1$ bound the number of distinct adversarial queries to the proof hash. Guess a query index uniformly in advance. At that first query save the prefix and run two continuations with independently sampled answers from that query onward. Preserve the same issuer, adversary tape, prior oracle replies, programmed proofs and disclosed credentials in the shared prefix. Each suffix uses fresh oracle and issuance randomness with the same base challenger. Use exactly these two continuations. The reduction can inspect the guessed hash input and verify both output proofs at its public key. This also handles the member form: the complete verification key occurs in that hash input, so the reduction never requests the designated honest receiver's credential just to reconstruct it.

For clarity, let $w$ be the simulated winning probability excluding a guess at an unqueried proof-hash input (loss at most $1/q$). A winning fresh input has never been programmed for a simulated statement. Given a shared prefix, index and fixed issuer secrets, let $p$ be the probability that a continuation wins using that index. Then $\mathbb E p=w/Q$, and the two-continuation probability is $\mathbb E p^2\ge(w/Q)^2$. Equal root challenges cost at most $1/q$. One can define these events using the honest receiver's hidden coins and the true class predicate for analysis. The reduction need only verify the forked transcripts and subsequently check (KeyEq) under the original public key.

On two wins the verified pair is identical. Neither path disclosed a credential authorizing its ciphertext. If the extracted vector equals a credential disclosed on *either* path, steps 3 and 4 make that credential authorize the same ciphertext, except on a commitment-binding failure. Hence the separating argument of step 5 applies to the union of the two issuance histories. With at most $m$ disclosures per run this union has size at most $2m$, giving separation probability at least $1-2m/q$. No failed retry contributes an additional issuance query. On any fork yielding a triple that passes (KeyEq) at the original key and a separating attribute, the reduction can distinguish two base messages perfectly. Otherwise it outputs zero. This turns any nonnegligible winning probability into a base distinguisher or a commitment-binding violation. In particular, let $w_{\rm real}$ be the original win probability, $\epsilon_{\rm sim}$ the change from simulating honest broadcasts, and $\epsilon_{\rm bind}$ an upper bound on producing inconsistent openings in the two-run experiment. Put $u=\max(0,w_{\rm real}-\epsilon_{\rm sim}-1/q)$. With advantage measured as a difference of acceptance probabilities, the constructed base distinguisher using at most $2m$ queries has advantage at least
$$\max\{0,(u/Q)^2-1/q-\epsilon_{\rm bind}\}\,\max\{0,1-2m/q\}.$$
In particular, outside the commitment-binding and base-reduction errors, the extracted vector is the vector of a disclosed credential in the union of the two issuance histories. The argument identifies the vector even when several credentials authorize the same target. The last factor conditions on the fork before drawing the separating attribute. A stand-alone proof-of-knowledge guarantee allowing arbitrarily many rewinds would not, by itself, justify the union bound.

### Binding a message to an honest broadcast {#message-binding}

**Game.** Give the adversary the honestly generated issuer and arbitrator secrets and any member credentials. An honest sender prepares a fresh header at a requested authorized depth. The adversary may see the header and encapsulated key before specifying the tag $M$. Allow up to $B$ header preparations, counting a header even if the adversary never supplies its tag. At preparation the challenger logs the blinded public key and $\vec C_0$. Each header may be finished once. At completion the challenger separately logs $(\mathsf{stmt},M)$. The senders’ ephemeral coins remain private. A win is an accepting proof for a pair $(\mathsf{stmt}',M')$ that was never logged and whose statement has the blinded public key and $\vec C_0$ of any prepared header, including one never finished. That covers a new tag on a logged statement. It also covers a new statement built on an honest header's ciphertext, as a recipient holding an authorizing credential might attempt: in both, bytes would be bound to an honest sender's header by someone else. An addressed recipient does derive the key; what it cannot do is bind a fresh pair to that header. Any successful member or arbitrator acceptance at that statement supplies such a proof. A new proof for a logged pair gives no win. Optional disclosures, when requested before sealing, may be supplied by the honest sender.

**Proposition.** In the classical programmable random-oracle model, rebinding an honest broadcast solves discrete log in $\mathbb G_2$. Let an adversary win the game with probability $\epsilon$ using at most $B$ header preparations, $N$ blinder entries of its own and $Q\ge1$ queries to the main proof hash, repeats included. Put
$$w=\max\!\Big(0,\ \epsilon-\frac{B(N+B)}{q-1}-\frac{B(Q+B)}{q}-\frac1q\Big)$$
Then a solver that runs the adversary at most twice outputs the discrete log of a given $D\in\mathbb G_2$ with probability at least
$$\max\!\Big(0,\ \frac{w^2}{Q}-\frac{w}{q}\Big)$$
The three terms deducted from $\epsilon$ are an occupied blinder entry at a preparation, an occupied proof-hash entry at a simulated proof, and a final verification at an unqueried input. The nearest standard notion is insider unforgeability of a signcryption Tag-KEM [@BD05, sec. 3.2], where the adversary holds the receiver's key. That game has a designated sender and counts any new encapsulation as a forgery. Here the sender is anonymous and freshness is of the pair, so a second proof for a logged pair is not a win; whether one can be produced efficiently is not claimed either way. In the honest-issuer restriction games the win condition can thus include either unauthorized origination or rebinding, with the sum of their bounds. Disclosure of the issuer secret is allowed for the rebinding event alone.

**Proof.** Given $D=[d]G_2$, generate setup, credentials and certificates with known coins. For each honest header independently draw $u$ uniformly from $\mathbb Z_q$, resampling if $D+[u]G_2=0$. Write $D_h=D+[u]G_2=[s_h]G_2$ and retain $u$. Conditional on $D$, these offsets give independent uniform nonzero exponents $s_h$. Choose $\rho$ uniformly nonzero and write $T=[\tau]G_2$, with $\tau=\vec k^\top\vec a\ne0$ known from setup. Compute
$K=e(G_1,[\rho\tau]D_h)$. Inspect the $H_\rho$ table before releasing the header or key. If $K$ already has an entry, abort. Otherwise insert $H_\rho(K)=\rho$ and obtain the exported key from the ordinary KDF oracle.

The real sender samples $z$ uniformly nonzero and queries $H_\rho$ at $K=e(G_1,T)^z$, reusing any existing answer. On a fresh input, couple its independent nonzero blinder $\rho$ to the reduction’s choice and set $u=z/\rho-d$. For fixed $d,\rho$ this is a bijection from nonzero $z$ to the offsets with $D+[u]G_2\ne0$. Both experiments then produce the same $K$, ciphertext coordinates and updated blinder table.

Write $\vec A=[\vec a]G_2$, $\vec U=[\vec v_U]G_2$ and $\vec W_i=[\vec w_i]G_2$. The reduction knows these exponents and computes $\vec C_0=[\rho\vec a]D_h$ and $\vec C_i=[\rho(x_i\vec v_U+\vec w_i)]D_h$ componentwise. It forms the blinded public key, certificate and remaining sender fields with their ordinary coins. Only the proof requires the unknown scalar. After $M$ is chosen, simulate this proof on the true pair using [Subtree proof transcript](#subtree-transcript). Thus every honest header embeds the same discrete-log challenge with its own offset.

Let $\epsilon$ be the real win probability, $Q\ge1$ bound all adversarial queries to the main proof hash (including repeats), and $N$ bound distinct blinder entries inserted outside honest preparations. After $i$ preparations the blinder table has at most $N+i$ entries. The next $z$ is fresh and $e(G_1,T)$ has order $q$, so the probability of an occupied entry is at most $(N+i)/(q-1)$. Summing over $B$ preparations costs at most $B(N+B)/(q-1)$. Simulating the main proofs costs at most $B(Q+B)/q$. Final verification at an unqueried input costs a further $1/q$. Let $w$ be $\epsilon$ less these three terms, truncated at zero.

The reduction forwards each adversarial proof-hash query to the forker’s oracle. A private table supplies the answers programmed for simulated proofs. The two tables can disagree only on inputs for logged statement–tag pairs. A winning pair is fresh, so its verifying query has the same answer in both tables. The general forking lemma applied to the underlying oracle gives two accepting runs at that query with distinct challenges with probability at least $\max(0,w^2/Q-w/q)$ [@BN06, lemma 1; @FJ25]. For responses $z_1,z_2$ and challenges $c_1,c_2$, relation (a) gives $s_h=(z_1-z_2)/(c_1-c_2)$ since $A'_1\ne0$. The first run identifies a prepared header with the same blinded key and $\vec C_0$; subtracting its saved offset $u$ gives $d$. This extraction requires no guess of the header index.

EasyCrypt checks the two-stage message-binding reduction through extraction for a lossless, rewindable adversary, assuming fixed-challenge simulation of the abstract sender proof. The honest prover retains its private witness and queries the proof hash after committing. A separate lemma proves equality of the honest and simulated transcript distributions at each fixed challenge for a common linear map and any sequence of three-branch positions. Applying that lemma to the full broadcast’s header, transcript and verifier remains a paper argument.

The mechanised game covers executions without honest gauge disclosures. When an honest sender supplies gauges between preparation and completion, the reduction retains the bit openings and simulates reach proofs in their separate hash domain. The argument in [What a gauge proves and what it reveals](#gauge-security) gives the additional programming loss to deduct from $\epsilon$ before truncation.

### What a gauge proves and what it reveals {#gauge-security}

The statements and checks are those of [Gauges: showing reach and origin](#gauges). A member first accepts the delivery with its own issuer key and the tag $M$, and checks each gauge against the statement from that verification. The text below calls a gauge a disclosure where the proof reads better that way.

**Proposition (origin-prefix soundness).** Use the honest issuer, disclosure and broadcast queries of the member game in [Restriction soundness](#restriction-soundness). The adversary outputs a member delivery, $M$, a designated honest receiver and an origin gauge $(p,T)$ for a prefix $p$ of some length $k$. It wins if the receiver accepts a fresh pair, the gauge verifies and no credential disclosed to the adversary has prefix $p$. The adversary may hold a credential authorizing the target. Under the assumptions of restriction soundness its winning probability is negligible.

**Proof.** Fork the main proof as in that game. On each winning path retain the gauge $(p,T)$ for its claimed prefix of length $k$, and put $m=\sum_{i\le k}2^{k-i}p_i$. The two transcripts have identical $Q_i$. Relation (b) gives extracted scalars $b_i,t_i^*$ opening the same commitments. With $m^*=\sum_{i\le k}2^{k-i}b_i$ and $T^*=\sum_{i\le k}2^{k-i}t_i^*$,
$$[m^*]G_1+[T^*]H=\sum_{i\le k}[2^{k-i}]Q_i=[m]G_1+[T]H.$$
If $m^*\ne m$ modulo $q$, then $T\ne T^*$ and
$$\log_{G_1}H=(m^*-m)/(T-T^*).$$
Except for a binding violation, $m^*=m$ modulo $q$ on each path, whatever prefix and level the adversary chooses on the other path. An extracted coordinate need not be a bit, so this alone does not give $b_i=p_i$. Every disclosed credential is a vector of bits. If the extracted vector equals one of them, $m^*$ and $m$ are integers below $2^k\le q$ that agree modulo $q$, hence equal, and that credential has prefix $p$. On each path all disclosed leaves lie outside that path’s prefix. The extracted vector is consequently absent from the union of both disclosure histories, contradicting the membership conclusion by the separating challenge in step 5 of [Restriction soundness](#restriction-soundness). The same fork bound applies with the binding error also counting the supplied gauges. The weights are fixed, so the gauge adds no oracle and no further error term. To simulate honest disclosures, sample each $Q_i$ from the requested sender bit, retain $t_i$ and compute $T$; simulate the main proof as before. This identifies a prefix of an issued credential. Its holders may include anyone who obtained a copy.

On a replayed honest statement, a level the sender did not open still requires its own scalar. Write $\vec v_k=(2^{k-1},\dots,2,1,0,\dots,0)\in\mathbb Z_q^\ell$ for the weights of level $k$, so that the honest scalar is $T_k=\langle\vec v_k,\vec t\rangle$. Take $\vec u=\vec e_k-2\vec e_{k+1}$ for $k<\ell$, and $\vec u=\vec e_\ell$ at the last level. Its inner product with $\vec v_k$ is one. Earlier levels omit both affected coordinates; at every later level their contributions cancel. Embed a discrete-log challenge $X=[x]H$ as $Q_i=[b_i]G_1+[t^0_i]H+[u_i]X$ with uniform $t^0_i$. The commitments have the honest distribution. Answer a request at any other level $k'$ with $\langle\vec v_{k'},\vec t^{\,0}\rangle$ and simulate the main proof. A gauge at level $k$ for the honest prefix has $T=\langle\vec v_k,\vec t^{\,0}\rangle+x$ because $H\ne0$, and yields $x$. A gauge for another prefix conflicts with the honest opening under commitment binding, in a reduction that knows every $t_i$. For a fixed honest statement and an adaptively selected level, guessing the level costs a factor $\ell$. If the adversary may replay any of $B$ honest headers, guess its preparation index as well and simulate the other headers with known openings; the resulting loss is at most $B\ell$. This argument concerns a level that the sender did not open. Anyone given a gauge can forward it. Producing an opening at a different, undisclosed level requires the corresponding scalar.

**Reach proofs.** Let $j$ denote the encoded depth and use one-based coordinate indices. To show “no wider than level $k$” ($j\ge k$), for $1\le k\le\ell$, use $i=k$ and $x=1-2b_k$. An eligible verifier uses its own bit at $k$. To show “at least as wide as level $k$” ($j\le k$), for $0\le k<\ell$, use $i=k+1$ and $x=0$. Put $B_i=\vec W_i'+[x]\vec U'$. In either case the prover demonstrates
$$\vec C_0=[s]\vec A',\qquad \vec C_i=[s]B_i.$$
With fresh uniform $r$, hash $R_0=[r]\vec A'$ and $R_1=[r]B_i$ as specified below to obtain $c$, and send $(c,z=r+cs)$. The verifier hashes $[z]\vec A'-[c]\vec C_0$ and $[z]B_i-[c]\vec C_i$ and compares the result with $c$. Both bounds at $k$ give exact depth. At the root or a leaf one inequality is automatic; for $\ell=0$ both are automatic.

**Lemma (statistical soundness of prefix shape).** In an honest issuer class with $q>2$, $A'_1\ne0$, $\vec U'\ne0$ and (V0), an accepted main proof fixes a unique nonzero $s$ and an initial segment of pinned id coordinates, except with probability at most $(Q_s+1)/q$ for $Q_s$ fresh proof-hash queries in the classical random-oracle model.

For a fixed false linear relation $F(w)=Y$ and fixed first message $R$, there is at most one challenge $c$ admitting $F(z)=R+[c]Y$. Subtracting two such equations would put $Y$ in the image of $F$. Apply this first to the common map: if (a) is soluble, $C_{0,1}$ fixes the unique $s$. At bit $i$ every branch includes the anchor $[s_i]A'_1=C_{0,1}$. If no branch has the required ciphertext shape for that $s$, all three maps are false. For fixed first messages each then permits at most one local challenge, so their sum permits at most one root challenge. Otherwise the pinned coefficients $+1,-1$ and free coefficient $0$ give distinct ciphertext values, and every free position before the last forces its successor free. Thus a false prefix shape leaves at most one root challenge for the fixed hash input. A union bound over fresh queries and a final guess proves the lemma without running a second transcript. This bound applies to fresh oracle inputs; previously returned honest proofs have true shape. It concerns the id coordinates; credential membership and the constant coordinate are treated in [Restriction soundness](#restriction-soundness).

**Corollary (reach).** The same one-challenge argument applied to the equal-exponent relation bounds false gauge acceptance by $(Q_g+1)/q$ for $Q_g$ fresh gauge queries and one final verification. The two domains are distinct. On the complementary good events the gauge uses the unique $s$ of (a). Pinning position $k$ implies $j\ge k$; a free position $k+1$ implies $j\le k$. These statements about the encoded prefix are statistical. For a receiver in that prefix, they mean respectively that the target is contained in, or contains, its level-$k$ subtree. Inferring that the originating credential lies in the former group also uses restriction soundness. Inferring eligibility solely from acceptance has the off-target error of [Acceptance outside the encoded target](#receiver-game), with the feedback bound when applicable.

**Privacy with disclosures.** Compare challenges with the same visible choice, order, levels and lengths of records and the same disclosed values, including the signed target bit for each pinned reach proof. Hold application data and other visible metadata fixed or identically distributed. For a true reach statement, sample $c,z$ uniformly, reconstruct both first messages and program the gauge oracle there. This has the honest law on a fresh input: for fixed $s$, $r=z-cs$ is uniform. The first coordinate on $A'_1$ gives at most $g(Q_g+g)/q$ programming loss for $g$ simulated reach proofs and $Q_g$ other entries. Simulated proofs can also be programmed in intermediate hybrids. Use independent masks for every reach proof and for the main proof; both kinds of responses involve the same $s$.

An origin record opens one combination of commitments. In the sender and target hybrids generate each $Q_i$ up to the deepest disclosed level as $[p_i]G_1+[t_i]H$ with fresh uniform $t_i$, retain the $t_i$ and compute each requested $T$ from them. Each commitment has the required uniform marginal. Requests at several levels use the same retained $t_i$. The main transcript simulation depends only on its public input and is valid jointly with those retained openings. This constructs the joint distribution; producing $T$ for independently supplied commitments from their bits alone would require a discrete log. The remaining masked fields have the distributions used in [Sender anonymity](#sender-anonymity). Eligible senders with the same disclosed prefix therefore remain indistinguishable under that game’s assumptions. Reach disclosures depend only on the target and the disclosure choice there. For a fixed sender, the target hybrids of [Scope of the policy extensions](#policy-scope) retain $K$ and the recipient view; attach the simulated reach proofs and the origin scalars computed from the retained openings to the same header. This preserves recipient privacy for candidate targets agreeing on all disclosures, up to the additional programming errors. Bind the resulting envelope when generating or simulating the main proof.

The records are transferable. Anyone with the statement and a forwarded lower-depth-bound proof can try both signs and learn the target bit at $k$. Choosing to disclose exact reach reveals the depth. A detached record establishes a fact about the broadcast wherever its bytes came from. To attribute the disclosure to the originator of a particular message, verify the main proof with the exact sealed envelope as $M$ and take the record from that envelope. Clear disclosures to an arbitrator fall outside these privacy claims. For outsiders observing only an encrypted envelope, the outsider target- and issuer-hiding games extend to confidential application encryption for equal-length records and matching visible metadata under their respective key-hiding hypotheses. In each endpoint’s reduction simulate the proofs, sample the disclosed commitments with their openings and compute the origin scalars, and use the exported-key hybrid to encrypt under an independent key. Under that key switch to encrypting a fixed string of the same length, then apply the header-hiding hybrid. Generate the main proof over the resulting sealed bytes at each step. In the exported-key game the adversary can encrypt under the candidate key to choose its tag. Giving it an additional ciphertext made under the hidden real key could confirm the candidate and falls outside that game.

### Acceptance outside the encoded target {#receiver-game}

**Game.** Use the member experiment of [Restriction soundness](#restriction-soundness), with one final delivery and no earlier receiver feedback. The adversary may choose the recipient after its queries. That leaf's credential must remain undisclosed. A win requires acceptance of a ciphertext that encodes a subtree under the original issuer key and excludes this leaf. Encoding here means equality to $\mathsf{Enc}$'s ciphertext components for some nonzero scalar $z$. This definition also applies after blinding because $z=s\rho$. It covers relayed ciphertexts and senders who hold an authorized key.

**Proposition.** Let $N$ bound the distinct inputs already evaluated at $H_\rho$ by the adversary and the broadcast oracles before the final delivery. The win probability is at most $\epsilon_{\rm sim}+\min(1,(N+1)/(q-1))$, where $\epsilon_{\rm sim}$ is the error for simulating the honest sender fields and proofs in this game.

**Proof.** Use the broadcast simulation of [Restriction soundness](#restriction-soundness). No broadcast reply uses the designated receiver's key, even if that leaf previously sent a broadcast. Issue disclosed keys independently and defer sampling the undisclosed leaf's scalar $r$ until delivery. Fix the issuer secrets, the transcript through the output, and the nominated leaf. The adversary has fixed the filter point and the ciphertext. For a winning encoding, $\vec C_0$ fixes $z$ and the nonzero vector $[z]\vec U$ fixes each coefficient. $z\ne0$ by the definition of an encoding, $r\ne0$ by step 1 of $\mathsf{KeyGen}$, and $\vec a^\top u\vec v\ne0$ by step 3 of $\mathsf{Setup}$ ([Base layer](#base-scheme)). The mismatch count $t$ lies between 1 and $\ell<q$. By [Correctness](#correctness), $\hat K=K\,e(G_1,G_2)^{-zr(\vec a^\top u\vec v)t}$ is uniform on $\mathbb G_T\setminus\{K\}$ as $r$ varies. It hits an old oracle input with probability at most $N/(q-1)$. At a new input the independent nonzero hash value matches the fixed filter point with probability at most $1/(q-1)$ since $A_1\ne0$. At $N=0$ the filter probability is exactly $1/(q-1)$ for a fixed nonidentity filter point. For larger $N$ only old inputs with the required hash value contribute, so counting all old inputs can overestimate the probability. Acceptance requires the filter match and the subsequent checks. For fresh statements the win condition of [Restriction soundness](#restriction-soundness) explicitly includes ciphertexts with no authorized encoding, so that separate bound covers malformed encodings. The deferred sampling uses both secrecy of this credential and the absence of receiver feedback.

### Receiver acceptance with feedback {#receiver-feedback}

Use the same final win condition as in [Acceptance outside the encoded target](#receiver-game). The adversary nominates one undisclosed leaf before its first delivery to that leaf, possibly after honest broadcasts and other credential disclosures. It may submit up to $F$ earlier deliveries to the same credential, seeing one bit on each occasion: whether $\mathsf{Receive}$ accepted. These deliveries may be arbitrary. In the one-bit game the receiver keeps its key output, diagnostics and timing private. The three-outcome variant below also reveals whether the filter matched on a well-formed ciphertext. Other admissible queries may continue between deliveries. The final delivery must encode a subtree excluding the nominated leaf.

**Proposition.** Let $N$ bound the total number of distinct $H_\rho$ inputs evaluated outside the receiver by the adversary and its auxiliary oracles. With adaptive honest-broadcast simulation error $\epsilon_{\rm sim}$ for this environment, the probability of a final win is at most
$$\epsilon_{\rm sim}+\min\left\{1,\frac{(F+1)(N+F+1)}{q-1}\right\}.$$
**Proof.** Simulate the honest sender fields as in [Acceptance outside the encoded target](#receiver-game). For any correctly typed ciphertext, including one outside the image of $\mathsf{Enc}$, the trial point for the nominated credential has the form $D E^r$. Indeed, put $L_y=\sum_i y_i\omega_i$ and $\vec C_y=\sum_i[y_i]\vec C_i$. By $\mathsf{KeyGen}$ and bilinearity,
$$\begin{aligned}
 D &= e([\vec k]G_1,\vec C_0),\\
 E &= e([L_y\vec v]G_1,\vec C_0)\,e([\vec v]G_1,-\vec C_y).
\end{aligned}$$
The challenger can compute both factors from its setup coins and the ciphertext. If $E=1$, the entire receiver decision depends on $D$, the public fields and the oracles, independently of $r$. If $E\ne1$, then $D E^r$ ranges once over $\mathbb G_T\setminus\{D\}$ for uniform nonzero $r$. A valid encoding that excludes the leaf always has $E\ne1$ by [Correctness](#correctness).

Compare with an experiment that answers previous deliveries exactly when $E=1$ and always returns rejection when $E\ne1$. An invalid length or undecodable ciphertext also yields rejection. This experiment's transcript is independent of the undisclosed $r$. Couple the experiments using the same $r$, adversary coins and random functions, including values at private receiver inputs. Their observable transcripts agree until the first acceptance at $E\ne1$. Real oracle evaluations on rejected deliveries reveal no extra value to the adversary. A final win requires such an acceptance either earlier, where the transcripts first diverge, or on the final delivery itself.

At each position on the comparison path, condition only on its prefix and oracle entries evaluated along that path. For $E\ne1$, there are at most $N+F$ old $H_\rho$ inputs. Each earlier $E=1$ reply can add at most one. The uniform trial point hits this set with probability at most $(N+F)/(q-1)$. At a fresh input the chance of matching the fixed filter is at most $1/(q-1)$. Subsequent checks can only reduce acceptance. Sum over the $F+1$ positions on this path, without conditioning $r$ on previous *real* rejections. This proves the bound even when replies determine the subsequent ciphertexts. Setting $F=0$ recovers the one-delivery estimate.

**Three outcomes.** Allow each earlier reply to report a miss, failure, or acceptance, and take $\epsilon_{\rm sim}$ for this feedback interface. Invalid length or an undecodable ciphertext gives failure before trial decryption in both experiments. After a filter match, failure includes a malformed suffix or a failed check. The comparison answers $E=1$ trials faithfully and reports a miss whenever $E\ne1$. Its transcript is still independent of $r$. The first differing reply now requires a filter match at $E\ne1$, precisely the event bounded above with the same $N+F$ old inputs. This also covers observing whether suffix decoding was reached ([Subtree wire format and decoding](#wire-objects)). The game reveals no elapsed times.

### Sender anonymity {#sender-anonymity}

**Lemma (same-target sender anonymity).** Fix one honest certified issuer, a target prefix, and any two of its honestly issued credentials whose leaves lie in that subtree. In a checking deployment the two senders may hold different certificates on that issuer key. Both must pass $\mathsf{AcceptCertificate}$ under the same arbitrator verification key. Give the observer the broadcast and auxiliary information fixed before the challenge, which may include the issuer secret, the signing key, and both credentials. Suppose that replacing an honest proof for either sender by a simulation on its public statement changes any efficient observer's acceptance probability by at most $\epsilon_{\rm ZK}$ in this experiment. The difference in acceptance probabilities between the two senders is at most $2\epsilon_{\rm ZK}$.

**Proof.** The two senders agree on every pinned bit. Use the same encryption randomness, so $\vec x$, $K$, the blinded public key and the ciphertext coincide. In a checking deployment, let $\phi_0,\phi_1$ be the two certificates’ nonzero signing scalars as characterized in [Adversarial certification](#chosen-arbitrator). Draw a uniform $\phi^\star\in\mathbb Z_q^\times$ and couple the adaptation coins as $\psi_i=\phi^\star/\phi_i$. Each coin is uniform, and both adapted certificates have signing scalar $\phi^\star$ on the same blinded vector. This coupling describes their distribution even when the observer knows the original signing coins. Conditional on these values and the fixed credentials, sample the remaining fields in order. The independent mask $\vec d_0$ makes $\vec K'_0$ uniform. The two independent entries of $\vec\mu$ mask both entries of $\vec P$ on the generator $A'_1$. Each fresh $t_i$ makes $Q_i$ uniform on the generator $H$. Even given all these values, the independent mask $\vec d_1$ makes $\vec K'_1$ uniform. Finally (V2) uniquely determines $S$ because pairing with $G_1$ is injective on $\mathbb G_2$. Thus both senders induce the same joint distribution of public statements and auxiliary inputs. Simulating the proof in each experiment yields the same intermediate view. The two replacements cost at most $\epsilon_{\rm ZK}$ each.

This lemma also covers a recipient that derives $K$ from the challenge, since that computation uses its credential and the broadcast. The bound assumes zero knowledge for the complete relation in [Checking a broadcast](#broadcast-verification). [Subtree proof transcript](#subtree-transcript) gives the simulation error for the specified transcript.

### Hidden target, key secrecy, and the derived point {#target-and-key-secrecy}

In all three claims the adversary may hold any set of member keys from the issuer, provided each key misses every challenge target.

**Claims.**

* *Hidden target.* Broadcasts to two candidate subtrees cannot be told apart, when none of the adversary's keys is in either subtree
* *Key secrecy.* After nominating a target, the adversary receives the header together with either the real 32-byte exported key or an independent uniform 32-byte string. It chooses a tag $M$ and receives the completed broadcast for $M$, then guesses which key it received. It may query the random oracles and request admissible credentials throughout. This is the key-before-tag order of [@AGKS05, sec. 2.1] in a chosen-plaintext game without a decapsulation oracle
* *Derived-point recovery.* An outsider cannot efficiently recover $K$. A holder of $\mathsf{mpk}$ can test a candidate $K^\star$ using $[H_\rho(K^\star)]A_1=A'_1$. The real point passes, and any fixed distinct point passes only on a hash collision ([The derived point can be checked](#derived-point-test))

**Reduction.**

1. *Remove the sender.* Simulate $\pi$, and produce the blinded key with no key by solving (V2) for $S$. This has exactly the distribution of [Sender anonymity](#sender-anonymity)
   * $\vec{\eta}_0, \vec{\eta}_1 \xleftarrow{\$} \mathbb{Z}_q^2$
   * $\vec{K}_0' = [\vec{\eta}_0]G_1$
   * $\vec{K}_1' = [\vec{\eta}_1]G_1$
   * $\vec{P} \xleftarrow{\$} \mathbb{G}_2^2$
   * $Q_i \xleftarrow{\$} \mathbb{G}_1$ for $i = 1, \dots, \ell$
   * $S = \vec{\eta}_1 \cdot \vec{A}' - T' - \vec{\eta}_0 \cdot (\vec{W}_n' + \vec{P})$
2. *Hidden target.* Play the game of [The modified CGW base scheme](#cgw-transfer), which is that of [@CGW15, sec. 7.1] with $T$ public, with the two target vectors and with the identity of $\mathbb{G}_T$ as the message in both worlds. The challenger returns a ciphertext $\mathsf{ct}$ under $\mathsf{mpk}$ for one of the two vectors, and the message masked by the derived point, which is $K$ itself. The reduction then does what a sender does, and uses step 1 for the rest
   * $\rho = H_\rho(K)$
   * $(\mathsf{mpk}', \sigma') = \mathsf{Sig.Adapt}(\mathsf{mpk}, \sigma, \rho)$
For step 2, $\mathsf{Enc}(\mathsf{mpk},\vec{x};z)$ and $\mathsf{Enc}(\mathsf{mpk}',\vec{x};z/\rho)$ have the same ciphertext ([Broadcast](#broadcast)). The reduction evaluates the two hashes normally. This step requires no programming of either oracle.

**Conditional key-secrecy lemma (one challenge).** Use message hiding from [The modified CGW base scheme](#cgw-transfer) for the admissible key queries above and assume the sender-proof simulator of step 1 in the same oracle environment. Model $H_\rho$ and $\mathsf{KDF}$ as independent random oracles. Compare two experiments. The first exports $\mathsf{KDF}(K)$ and the second exports an independently sampled key of the same length. In both experiments hand out the honest header and candidate key together, and wait for the adversary’s tag before completing the sender proof. Simulate that proof on the resulting statement and tag. Fresh first-message masks give the programming bound of [Subtree proof transcript](#subtree-transcript), including proof-hash queries made while choosing the tag.

In *each* experiment make the following base-game replacement. Use the same target in the two challenge branches and choose messages $1$ and a fresh uniform $R\in\mathbb{G}_T$. Use the returned masked message $W$ wherever the reduction needs the point to construct the header. In the first experiment also export $\mathsf{KDF}(W)$; in the second continue to export an independent key. The reduction discards $R$ after submitting the messages. In one branch $W=K$; in the other $W=KR$ is uniform independently of the base ciphertext and issued keys. In both branches the reduction can adapt the certificate and generate the simulated public statement using $H_\rho(W)$ without learning the encryption scalar. Run the adversary’s tag selection on the header and candidate key in each branch and simulate the proof only after that selection.

It remains to compare the two experiments with uniform $W$. Couple both to an experiment that chooses an independent scalar for the header and an independent string for the exported key. Until an oracle query at $W$, the oracle values assigned there are invisible except through those two values, whose joint distribution is exactly the sampled scalar and string. In the independent experiment $W$ is absent from the view. The header, the candidate key, the tag chosen from both and the simulated proof for that tag are coupled across the two experiments until a query at $W$. The probability of such a query, including queries before the challenge, is at most $Q_H/q$ for $Q_H$ total queries to the two oracles by the adversary and auxiliary simulations, excluding the defining challenge calls. Coupling each experiment separately therefore costs at most $2Q_H/q$. With advantage measured as a difference of acceptance probabilities, key distinguishing advantage is bounded by the two base-game advantages, this statistical term, and the proof-simulation errors at the two real endpoints.

**Recovery of the derived point.** With the same base challenge, a reduction compares the adversary's output with $W$. In the real branch this tests recovery of $K$. In the uniform branch the preceding coupling bounds success by $(Q_H+1)/q$, counting the final guess. This gives a recovery bound even though a supplied candidate can be checked publicly.

**Scope.**

* The single-challenge arguments use the base theorem of [The modified CGW base scheme](#cgw-transfer) under SXDH. They require a simulator for the full proof statement. [Several challenge broadcasts](#several-broadcasts) composes the games over several broadcasts.
* The outsider game excludes keys that decrypt either target. The common-recipient result in [Scope of the policy extensions](#policy-scope) keeps the derived point in the coalition's view and requires each credential to give the same read outcome under both targets. Outcomes that differ distinguish the targets directly.
* The privacy games allow chosen plaintexts and exclude receiver feedback

### Issuer hiding {#issuer-hiding}

**Game.** Generate two independent honest issuers of the same dimension and certify both under one honestly generated arbitrator key. Give the observer both public keys and certificates, and the arbitrator's entire signing state, including its signing randomness. It holds no member key or issuer secret from either issuer. For one challenge it nominates a subtree and an eligible sender for each issuer. Under a hidden bit the challenger returns only the public broadcast from the selected issuer. Both challenges have the same public dimensions and policy format. There is no delivery metadata or receiver oracle in this game.

**Proposition.** For equal challenge targets the difference of acceptance probabilities is at most twice the following per-issuer cost: one sender-proof simulation error, one modified base message-hiding advantage, $Q_H/q$, and $h(\epsilon_2/(1-1/q)^2+1/q)$, where $h=2n+5$, $\epsilon_2$ bounds the DDH advantage of a row reduction in $\mathbb G_2$, and $Q_H$ bounds queries at candidate raw points to the two encapsulation oracles. Distinct targets add at most two outsider target-hiding transitions, through the common root target. All bounds concern the stated classical oracle environment.

**Proof.** Fix the selected issuer. Generate the other issuer and the signing state locally. Sign the challenge issuer's public key, retaining the signing coins in the observer's view. Simulate the sender proof and masked fields as in [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy). In the base message game submit the same target with messages $1$ and an independent uniform $R\in\mathbb G_T$. Use the returned masked point $W$ as the input to $H_\rho$ when adapting the certificate. In the real branch this reproduces the header with the simulated proof. In the random branch $W$ is uniform independently of the base ciphertext and the signing state. Couple this branch to a header using an independently sampled nonzero $\rho$. Until a query at $W$ the two views agree by lazy sampling; its probability in the independent experiment is at most $Q_H/q$, including prechallenge queries. Thus the signing state is present already at the step that decouples the scalar.

Write $V$ for the selected public vector and $V'=[\rho]V$. The ciphertext can now be generated entirely from $V'$ and a fresh uniform nonzero scalar $s=z/\rho$, independent of $(V,V')$. An adapted signature on $V'$ has the exact distribution of fresh signing: its signing scalar is the original nonzero signing scalar times independent uniform $\psi$. This equality holds even given the original signing coins. Hence the rest of the header, including the simulated proof, can be sampled from $V'$, the target and the signing key.

This is class hiding of the message space under DDH [@FHS14, def. 18 and prop. 1]; the hybrid gives the explicit bound for an honest public vector. The coordinates of an honest public vector $V$ are independent uniform nonidentity points. Conditional on $\vec a$ with nonzero coordinates, its projections of the independent matrix columns and of $\vec k$ are independent and uniform before rejection. Once the projected $u$ column pair is nonzero, the additional test against independent $\vec v$ succeeds with the same probability for every such pair ([The modified CGW base scheme](#cgw-transfer)). Replace each coordinate of $V'$ in turn by an independent nonidentity point. For one row embed a DDH tuple $[d]G_2,[v]G_2,[t]G_2$ as the common scalar's encoding, the row of $V$, and the row of $V'$. Abort on $d=0$ or $v=0$ in either branch. Sample the other rows of $V$ as known nonzero multiples of $G_2$. Use independent points for the rows already replaced and multiples of $[d]G_2$ for those still correlated. The pass probability is $(1-1/q)^2$, and restricting the independent challenge row to nonidentity costs at most $1/q$. Only the initial real broadcast needed a certificate adaptation; these hybrid signatures can all be produced with the known signing key.

After all $h$ replacements the challenge vector is independent of both certified public keys. With a common target the terminal views coincide. If the targets differ, use the root as a common reference target and apply outsider target hiding at each issuer with its nominated sender held fixed. There are no corrupted receiver queries to restrict this change. [Several challenge broadcasts](#several-broadcasts) and [Adversarial certification](#chosen-arbitrator) extend the game to multiple challenges and adversarial certification.

### Several challenge broadcasts {#several-broadcasts}

Use one hidden bit for at most $k$ sequential challenges with fresh sender coins in a common suite and shared random oracles. At each challenge the adversary nominates two eligible descriptions of the same public dimensions. For outsider target hiding they specify two targets of one honest issuer. For key secrecy they specify one target and on each round the challenger gives it the header together with either the derived key or an independent uniform string, takes its tag, and returns the completed broadcast before the next round. In both games every disclosed credential must miss all applicable candidate targets, including for disclosures before nomination. For issuer hiding the descriptions choose between the same two certified issuers, with eligible senders and targets. The observer has the signing state and no member keys of either issuer. It sees the public headers only. All games retain the one-challenge restrictions on feedback and metadata.

**Proposition.** Let $\delta$ bound one change of challenge with the sender fields already simulated, using the base, oracle and, for issuer hiding, public-vector transitions of the corresponding one-challenge proof. With the running time and total query budget of the following reduction, the $k$-challenge advantage is at most $k\delta+2\epsilon_{\rm aux}$. Here $\epsilon_{\rm aux}$ bounds simulating all honest challenge headers as a batch at either outer endpoint. One may instead use the sum of the individual hybrid bounds.

**Proof.** First simulate the sender fields and proofs of all headers, paying the batch simulation error at each endpoint. Switch the rounds in chronological order from the left experiment to the right. At the changed round embed the one-challenge game with its sender fields simulated (its base and oracle terms are bounded by the stated one-challenge bound). For every other round the reduction knows the required side, samples fresh $z$, and generates the ciphertext, both encapsulation hashes as needed, and the adapted certificate from the issuer's public data. It samples the masked fields and simulates the proof as in [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy). In each key-secrecy round it supplies the header and candidate key before collecting the tag and simulating the proof. Thus it needs no credential for these senders. Use a single lazy oracle table throughout, including proof programming, and count these calls in the reduction's query budget. This preserves repeated raw inputs, correlations from reused public keys, and all adaptive choices. Disclosed keys come from the one-challenge oracle and are admissible at the embedded round. If that round is never reached the adjacent hybrids agree. Summing the gaps proves the bound. For issuer linkage take the two issuer sequences $(0,0)$ and $(0,1)$: only their second round changes, giving $\delta+2\epsilon_{\rm aux}$ for distinguishing two broadcasts from one issuer from one broadcast from each.

### Adversarial certification {#chosen-arbitrator}

**Game.** Give the observer two independent honest issuer public keys. It supplies one common arbitrator verification key and a certificate for each issuer, retaining all its state. All inputs are typed prime-order group elements of the prescribed dimensions. If either certificate fails $\mathsf{Sig.Verify}$, the game outputs zero before the hidden bit is used. Otherwise run the one-challenge issuer game of [Issuer hiding](#issuer-hiding). Neither issuer secret nor a member credential is disclosed. This models selective refusal to certify without conditioning the advantage on successful certification. The rejection step is $\mathsf{AcceptCertificate}$ ([Setup, certification, issuance](#issuance)), which a sender runs before its first broadcast under a certificate, so the construction establishes this precondition.

**Proposition.** The equal-target issuer bound of [Issuer hiding](#issuer-hiding) also holds in this game. Distinct targets incur the same outsider target-hiding transitions.

**Proof.** For each challenge bit, simulate the proof and decouple $\rho$ with the base message transition as before. Run the observer's certification algorithm on the two original public keys, and use its returned certificate for public adaptation. This transition needs neither the signing key nor the issuer secret. After decoupling, the header can be generated using only the two public vectors, the certificates, a fresh $\rho$, and independent $s$.

Now replace the *pair of issuer keys presented for certification*. In the auxiliary experiment draw $V_0$ with its honest public distribution and set $V_1=[d]V_0$ for uniform nonzero $d$. The row hybrid of [Issuer hiding](#issuer-hiding) bounds the gap from two independent public vectors by $h(\epsilon_2/(1-1/q)^2+1/q)$ for each fixed bit. Here the reduction runs the entire certification and challenge computation on its input pair. In particular, it never has to sign a hybrid vector under the observer's key. A rejected certificate contributes zero on both sides of the bit comparison in the auxiliary game.

Fix the prechallenge transcript and the observer's state on a run where both certificates were accepted. The blinded vector $V'$ is uniform on the same class whichever issuer is selected. Write $M=(M_1,\ldots,M_h)$ for either certified vector. Step 1 of $\mathsf{Sig.Verify}$ ([The arbitrator's certificate](#issuer-certificate)) ensures $Y_1\ne0$, so $Y_1=[1/\phi]G_1$ for a unique nonzero $\phi$. Step 3 and nondegeneracy then give $Y_2=[1/\phi]G_2$. Writing $X_i=[\alpha_i]G_1$, step 2 gives $Z=[\phi]\sum_i[\alpha_i]M_i$. These exponents are used only to describe the law. Given $V'$, adaptation therefore has the signature law with a fresh uniform scalar $\psi\phi$ for either input certificate, even if the weighted sum is zero. The law is the same for any two valid certificates on one vector, so senders who obtained their certificates separately are covered. This step is perfect adaptation under malicious keys [@FHS14, def. 20 and lemma 1], rederived here because the groups are exchanged. The ciphertext and remaining simulated fields depend only on $V'$ and the common target. Thus the two conditional views coincide, including the retained certification state. Summing the two endpoint costs proves the claim. To change a nominated target to the common root, run the same certification algorithm inside the outsider target reduction and adapt the supplied valid certificate. Nothing in the argument requires honest generation of the common arbitrator key.

\newpage

## Security boundaries and assumptions {#security-boundaries}

### Members recognise their own issuer {#issuer-recognition}

Given the full certified broadcast, any member key of the issuer satisfies (KeyEq) against the transmitted $[\rho]\mathsf{mpk}$, regardless of the target. This recognition test uses the blinded public vector. The compact member delivery carries only its first point $A'_1$. [Issuer hiding](#issuer-hiding) excludes holders of candidate issuers’ credentials. A matching recipient derives $K$ and $\rho$, both included in the recipient-privacy game ([Scope of the policy extensions](#policy-scope)).

### $S$ {#representation-of-s}

Anyone can satisfy (V2) alone. Membership extraction needs the proof of knowledge of $\vec{f}$ and $\vec{g}$ in (c). Existence of a representation is automatic in a cyclic group with a nonidentity base. The issuer can satisfy (c) using $\vec{k}$ and can already issue any member key.

### Degenerate values {#degenerate-values}

* Identity components in $\mathsf{mpk}'$ make everything trivial; the non-identity checks in (V1) rule them out. They also guarantee that $A_1'$ is a generator, which [Sender anonymity](#sender-anonymity) uses
* $H$ must have no known discrete log relative to $G_1$ and no relation to any public key. If a sender knew $\log H$ they could open a $Q_i$ either way and pin a bit to a neighbour's value
* $r = 0$ in a key makes that key decrypt every target, and $\vec{a}^\top u\, \vec{v} = 0$ in an issuer's secrets does the same for all of its keys, with no identity element anywhere in $\mathsf{mpk}$. $\mathsf{KeyGen}$ and $\mathsf{Setup}$ exclude them, and step 2 of $\mathsf{KeyVerify}$ lets a member confirm both ([Base layer](#base-scheme), [A key can be checked against the public key](#key-verification))
* For $s = 0$, every ciphertext element is the identity, all three branches of (e) hold at once so any target can be claimed, and $K$ is the identity, so everyone has the encapsulated key. (V0) rules it out; given (a) and $A_1' \ne 0$ it is equivalent to $s \ne 0$.

### Uniform nonces and the trial point {#nonce-and-trial-point}

**Proof nonces.** Sample the masks for the sender’s first messages independently and uniformly from $\mathbb Z_q$, with fresh randomness for every proof. For an id bit $b$, the public response is $k+cb$. A biased mask $k$ can make the responses for $b=0$ and $b=1$ distinguishable, compromising sender anonymity. The member holds no long-term secret scalar. The transcript simulation assumes uniform masks. The same freshness and uniformity requirement applies across the optional reach proofs that reuse $s$ as a witness ([Gauges: showing reach and origin](#gauges)).

**Trial decryption.** Use the suite’s fixed-width encoding and constant-time conversion, encoding and hashing of the trial point $\hat K$, including on deliveries that miss the filter. Anyone with the issuer public key can shift the base ciphertext so that the trial point is multiplied by a known factor $e(G_1,T)^d$ for every credential. A member therefore processes related points even on deliveries it subsequently rejects. Stripping leading zeros or taking time that depends on the point can disclose information about those points across trials. The filter compares a hash-derived value and exposes no bits of the raw encoding directly. [Receiver acceptance with feedback](#receiver-feedback) models the decision and whether processing continued after a filter hit. It gives no bound for finer timing or partial leakage of the trial point.

### Zero knowledge and extraction in one game {#simulation-and-extraction}

Restriction soundness requires extracting from the adversary's proof while honest senders are simulated. The reduction extracts once, at one guessed hash query, and no oracle answer in it needs a witness: honest proofs are simulated and keys come from the base challenger. So the cost of rewinding does not compound as it does when each of many adaptive queries needs its own extraction [@SG02, sec. 2.7].

### The certificate is the arbitrator's, not the members' {#local-verification}

A member who ran $\mathsf{ArbCheck}$ exactly as the arbitrator does could be fooled by an arbitrator colluding with one member. The arbitrator signs a doctored key in which each $\vec{W}_i$ is shifted by $[\delta_i]\vec{U}$, with $\vec{\delta}$ chosen orthogonal to the colluder's key vector. The colluder's real key still satisfies (KeyEq) against it, and every statement holds for a subtree on the colluder's path. Under the real public key, though, the same ciphertext encodes $\vec{x} + \vec{\delta}$. For example, with two id bits, member $(0,0)$ claims the whole group and reaches exactly the leaves $(0,0)$ and $(1,1)$.

The certificate says "the arbitrator approved this key". It does not say "this is your issuer's key", and a member cannot test that from the wire, since proportionality of two vectors in $\mathbb{G}_2$ is a DDH question. Hence [Receive, and check](#receive): the member recomputes $[\rho]\mathsf{mpk}$ and uses their own copy throughout. The doctored key keeps the issuer's own $\vec{A}$, so the members the attack reaches pass the test in step 2 of $\mathsf{Receive}$. Their $\mathsf{Check}$, against their own $\mathsf{pk}$, then fails, because every statement was proved over the doctored key.

### A certificate is checked before it is used {#certificate-acceptance}

$\mathsf{Sig.Adapt}$ multiplies its input by scalars. From a certificate that verifies it produces a uniformly distributed valid certificate on $[\rho]\mathsf{mpk}$, and nothing else of the input survives ([Adversarial certification](#chosen-arbitrator)). A defect in the input does survive. Take a valid certificate and replace $Y_2$ by $[m]Y_2$ for $m\ne1$. It fails step 3 of $\mathsf{Sig.Verify}$, and every broadcast sent under it satisfies
$$e(G_1, Y_2') \cdot e(-[m]Y_1', G_2) = 1$$
whatever $\rho$ and $\psi$ were. Replacing $Z$ by $Z + [m\phi]M_1$ for $m\ne0$ instead fails step 2 and gives
$$e(-Y_1', Z') \cdot e([m]G_1, M_1') \cdot \prod_i e(X_i, M_i') = 1$$
Either is a pairing-product check that anyone can run for a candidate $m$ from the certified broadcast and $\mathsf{apk}$. Whoever supplies certificates can therefore give each member a different $m$ and name the sender of every broadcast, or give each issuer's members a different $m$ and name the issuer. The supplier may be the arbitrator or anyone a member takes a copy from.

* **Who sees it.** The arbitrator and anyone on the path to it. The member form of a broadcast carries no certificate
* **The harm is identification.** A marked broadcast fails (V1), so an honest arbitrator drops it. An arbitrator that planted the mark can forward it regardless, so a sender cannot detect a mark from what happens to its broadcasts
* **Both pairing equations are needed**, as the two marks show, and so is step 1: with $Y_1 = Y_2 = 0$ and a key whose weighted sum vanishes, any $Z$ passes both equations
* **Common arbitrator key.** If only one sender’s certificates verify under a particular key, verification under that key identifies the sender of a certified broadcast. Distinct verification keys can agree on an issuer vector. The anonymity game fixes one $\mathsf{apk}$ for all candidate senders

$\mathsf{AcceptCertificate}$ is run by the member because the member is the party exposed. It takes two pairing-product checks with $2\ell+10$ terms in total, once per certificate.

### The derived point can be checked {#derived-point-test}

The wire carries $A_1' = [H_\rho(K)]A_1$, so anyone who has $\mathsf{mpk}$ can test a candidate for $K$. Two consequences:

* $K$ is never used directly. It goes through $H_\rho$ and $\mathsf{KDF}$ only, and [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy) claims that $K$ cannot be computed, not that it looks random
* A recipient who passes $K$ to someone holding $\mathsf{mpk}$ gives them the key of that one broadcast, in a form they can verify. It says nothing about any other broadcast and nothing about the recipient's key

### Forwarding and replay {#replay}

Forwarding a broadcast unchanged or re-randomising only $\sigma'$ preserves acceptance by the arbitrator and the original recipients. [Restriction soundness](#restriction-soundness) excludes replay. A relay can recognise repeats by hashing the unchanged $\mathsf{stmt}$. Rate limits on fresh broadcasts are a separate application decision.

### A sender can widen a broadcast out of band {#out-of-band-disclosure}

A receiver whose count is $t = \langle \vec{x}, \vec{y} \rangle$ derives, by the formula of [Base layer](#base-scheme),
$$\hat{K} = K \cdot E^{-t} \qquad E = e(\vec{K}_0, [s]\vec{U}')$$
The mismatch factor $E$ contains the receiver's own hidden $r$, and forming it takes $[s]\vec{U}'$, which nobody but the sender has. A receiver outside the target learns nothing from $\hat{K}$, not even $t$ ([Hidden target, key secrecy, and the derived point](#target-and-key-secrecy)), and two of them cannot pool, because each has a different $E$.

The sender does know $s$. If they publish the pair $[s]\vec{U}'$, every member of the issuer can compute their own $E$ and recover $K$ by trying $t = 0, \dots, \ell$, recognising the right one with the test of [The derived point can be checked](#derived-point-test).

* For the subtree policy this gives a sender nothing. Depth 0 already addresses the whole group, and a sender can always pass the key on
* For policies that limit how widely a member may broadcast ([Broadcast radius set by the issuer (modelled)](#clearance)) it is a way round the limit. It costs one pair in $\mathbb{G}_2$ per broadcast, reveals nothing about the sender's key, and opens the broadcast to members of the issuer only. It does not pass the arbitrator, so it needs a channel of its own. Those policies constrain the broadcasts a checking arbitrator accepts. A sender can still disclose key material out of band

### Binding an application payload {#payload-binding}

Every addressed member holds the encapsulated key and can create an authenticated ciphertext under it. To establish which ciphertext the originator bound, the sender supplies the complete sealed bytes as $M$ and the receiver supplies the bytes it received. [Binding a message to an honest broadcast](#message-binding) then covers those exact bytes. With empty $M$, acceptance authenticates only the encapsulation. Binding permits replay of the original pair and says nothing about who composed the plaintext before it reached the sender.

\newpage

## Policy extensions {#policy-extensions}

Two policies use the mismatch count of [Correctness](#correctness). [Broadcast radius set by the issuer (modelled)](#clearance) limits the sender’s choice of depth. [An issuer policy and a sender policy together (modelled)](#channels) requires both a prefix match and the channels specified by the receiver’s key.

In both experiments each recipient runs $\mathsf{Receive}$ on the member form using its own issuer key and the policy verifier. These verifiers read the witness in the clear, so the experiments test authorization and key recovery. The privacy claims in [Scope of the policy extensions](#policy-scope) require a simulator for each policy proof.

The clearance and channel policies use three relations already present in the subtree proof. Each coordinate takes a value from a small public menu, possibly tied to a committed bit. Linear equations constrain ciphertext coefficients, and links constrain neighbouring coordinates. The relation count grows linearly. Transcript cost depends on the proof realization. Each new block also needs a counting table ([Correctness](#correctness)).

### Broadcast radius set by the issuer (modelled) {#clearance}

The key carries clearance bits $o_1, \dots, o_\ell$ next to the id bits. $o_i = 1$ means "may leave bit $i$ unpinned". The ciphertext puts 0 on the clearance coordinates.

* $\vec{y} = (b_1, \dots, b_\ell,\; o_1, \dots, o_\ell,\; 1)$
* $\vec{x} = (x_1, \dots, x_\ell,\; 0, \dots, 0,\; x_n)$

Two changes to the statements:

* In (e), the don't-care branch for id bit $i$ additionally requires the commitment to $o_i$ to open to 1
* Each clearance coordinate $\ell + i$ gets a fixed statement, with no choice
  * $\vec{C}_{\ell + i} = [s]\vec{W}_{\ell + i}'$

Counting table: a clearance coordinate has one row, coefficient 0, which adds 0 whatever the receiver's clearance bit is. The id bits keep the table of [Encoding a subtree](#subtree-encoding).

For example, clearance can permit a team member to address a team and a manager to address a department. With three identifier bits and four clearance levels, 10 of 32 model broadcasts passed the arbitrator's check. Across those trials each recipient obtained the sender's key exactly when the broadcast was permitted and its leaf matched the prefix. The vector grows from $\ell+1$ to $2\ell+1$ coordinates.

### An issuer policy and a sender policy together (modelled) {#channels}

A second block of $w$ coordinates carries channels: bits $\kappa_1, \dots, \kappa_w$ in the key, set by the issuer, and bits $\gamma_1, \dots, \gamma_w$ in the ciphertext, set by the sender.

* $\vec{y} = (b_1, \dots, b_\ell,\; \kappa_1, \dots, \kappa_w,\; 1)$
* $\vec{x} = (x_1, \dots, x_\ell,\; 1 - \gamma_1, \dots, 1 - \gamma_w,\; x_n)$
* $\langle \vec{x}, \vec{y} \rangle = \#\{\text{mismatched pinned id bits}\} + \#\{\text{required channels that are off}\}$

Channel $j$ contributes $(1-\gamma_j)\kappa_j$ to the inner product and adds nothing to $x_n$.
$$\begin{array}{@{}lcc@{}}
\text{Choice at channel }j & \text{Coefficient} & \text{Contribution} \\
\hline
\text{Off } (\gamma_j=0) & 1 & \kappa_j \\
\text{On }  (\gamma_j=1) & 0 & 0
\end{array}$$
A sum of two counts is zero only if both are, so a receiver must be in the subtree **and** satisfy the channel rule. Lengths add: $\ell + w + 1$ coordinates.

The sender side composes the same way; for channels the rule is "I may only switch on channels I hold", one two-way OR per channel. With two identifier bits and two channels, 18 of 32 model broadcasts passed the arbitrator's check. Across those trials each recipient obtained the sender's key exactly when the broadcast was permitted, its leaf matched the prefix and every channel it required was on.

* **Channel direction.** A receiver matches when its leaf has the selected prefix and every channel required by its credential is enabled. With no channel requirements, only the prefix matters. The reverse rule, in which only channel holders may read, would use ciphertext coefficient $\gamma_j$ and key bit $1-\kappa_j$ at the same coordinate cost. The experiment covers the requiring direction
* **Recipient statement.** With the requiring direction, a sender who switches on fewer channels than their own key requires cannot read the broadcast back. For this policy statement (d) covers the id block only. That needs the $\mathbb{G}_2$ commitment split into one sum per block, $\vec{P}_{\text{id}}$ and $\vec{P}_{\text{ch}}$, with (V2) using both and (d) only the first: two more elements of $\mathbb{G}_2$ per extra block

Combining with OR instead of AND multiplies the two tests, which needs products of features in the key. That is where quadratic growth would come from.

### Scope of the policy extensions {#policy-scope}

Any leaf in the target subtree can send under the subtree policy. Clearance also requires a credential authorizing the depth. In the channel experiment a sender must hold every channel it enables, and a receiver’s leaf must match the prefix with every required channel enabled. The privacy game below asks what receivers learn beyond their read outcomes.

To analyze another policy, one must give its key and ciphertext encodings, characterize the readers by its counting table, and show that the sender relation enforces the permitted choices. An anonymity claim must specify which sending keys are compatible with the same public policy outcome. Privacy for eligible receivers requires its own leakage definition. [A sender can widen a broadcast out of band](#out-of-band-disclosure) describes the scope of sender restrictions when a sender also communicates outside the protocol.

**Recipient-privacy game.** Fix one honest issuer and policy, public dimensions, and the honest sender's leaf and attributes before issuance. The adversary obtains an honestly issued coalition of its choice and nominates two distinct targets authorized for that sender. Require each coalition credential to have the same read outcome on both targets, with at least one credential eligible on both. Give the adversary one honest broadcast for a uniformly selected target. It retains the credentials, candidate targets, issuer public key and public parameters, and can derive the challenge key, $K$ and $H_\rho(K)$ through an eligible member. The adversary guesses the selected target. The issuer secret and the sender's fresh randomness stay private. The only credentials disclosed are the coalition keys. For the tree, the two targets can be prefixes at different depths. For channels, eligibility includes each receiver's required-channel test.

**Proposition (two targets fixed before issuance).** Suppose the two targets are specified before the first coalition key is requested. Assume that after choosing the ciphertext, derived point and blinded issuer key, all remaining sender fields can be simulated from these public header inputs and the fixed policy dimensions as in [Hidden target, key secrecy, and the derived point](#target-and-key-secrecy), without access to the hidden target or credential. Assume the policy count cannot wrap in the scalar field. Under SXDH, the two broadcasts are indistinguishable in this game, even if the observer also receives the raw point $K$. The subtree simulation is given in [The sender's proof](#sender-proof) and [Sender anonymity](#sender-anonymity). For a policy extension this statement is conditional on the corresponding simulation for its changed relation and commitment blocks.

**Proof.** Simulate the sender, then use the endpoint conditioning and ciphertext transition of [The modified CGW base scheme](#cgw-transfer). In these games write $c$ for the challenge vector in the exponent of $\vec C_0$. Generate the header from the actual ciphertext and $K=[\vec k^\top c]_T$, including its oracle-derived scalar and adapted certificate. Each DDH reduction can form this $K$. Keep keys that match both targets ordinary. Convert only the keys that miss both to semi-functional keys in issuance order. This classification is known when the query arrives. In the key embedding an ordinary matching query uses a scalar multiple of the encoded issuer direction, just like any other ordinary query. The middle matrix translation requires a nonzero inner product only at the distinguished, nonmatching query. All other key vectors in the first key component remain on the issuer line at this transition. Thus the same two key hops per nonmatching query suffice. Reject a query with unequal permitted outcomes for the fixed targets.

In the terminal game $c$ and $\vec a$ are linearly independent. Fix them and $u$. There is a unique matrix $D$ satisfying $D^\top\vec a=0$ and $D^\top c=u^\top c$, since these two columns specify the linear map on a basis. To switch from $\vec x_0$ to $\vec x_1$, translate
$$\omega_i\ \longmapsto\ \omega_i+(x_{0,i}-x_{1,i})D.$$
Each public projection and every challenge ciphertext component stays fixed, as do $T$, $K$ and both hashes. For a common recipient, $\langle\vec x_0-\vec x_1,\vec y\rangle=0$, so its entire ordinary key stays fixed. For a nonrecipient, the change to the second key exponent is a multiple of $J\vec a$ because $D^\top\vec a=0$. Translate that key's independent uniform semi-functional mask to cancel the change. This is a reversible translation of the coins for each fixed transcript, including adaptive queries for the predeclared target pair. The terminal views are identical. Each side pays the per-bit path bound in [The modified CGW base scheme](#cgw-transfer) and its proof-simulation error. The proof retains $K$ throughout, as a common recipient can derive it.

**Corollary (targets nominated after issuance).** For the subtree, clearance and requiring-channel policies, the same game with adaptive nomination has a polynomial bound. Put $w=0$ when there are no channels. At most $2(\ell+w)$ target changes suffice. Each costs at most twice the per-endpoint path bound of [The modified CGW base scheme](#cgw-transfer); replacing honest sender fields by their simulation and back costs the simulation errors at the two outer endpoints. The extension claims have the same policy-specific simulation hypothesis as the proposition.

**Proof.** Fix the sender credential as in the game. The intersection of two authorized reader sets uses the deeper of the two prefixes on its path and, for channels, the intersection of the enabled masks. It is an authorized send: the deeper prefix was already permitted and every channel retained was permitted. Take a path from the first target to that intersection by pinning additional prefix bits in order, then disabling channels. From the intersection reach the second target by unpinning suffix bits in reverse order and enabling channels. Schedule one slot per coordinate in each phase, skipping moves the nominated pair does not require. Every common recipient stays eligible. A credential missing both endpoints also misses every intermediate target, since the first leg only shrinks the first reader set and the second leg stays within the second reader set.

For a fixed slot, the possible nonzero change in the ciphertext vector has a direction $d$ known *before* issuance. For a channel it is the channel unit vector, up to sign. When pinning id position $i$ it has entry $1-2b_i$ at $i$ and $b_i$ at the constant coordinate, zero elsewhere; unpinning reverses the sign. The sender's bits are fixed for the reduction. Thus each incoming key can be classified by $\langle d,\vec y\rangle$ immediately. Keep all keys with zero projection ordinary. Convert only keys with nonzero projection to semi-functional keys. On an admissible transcript where the slot changes the target, every such key misses both adjacent targets: its two counts differ, and its read outcome agrees across the whole path. The distinguished-key translation in [Computational key hybrids with public $T$](#key-hybrids) therefore has its required nonzero factor. Its transcript-wise argument applies also to a key obtained before nomination.

At the terminal switch for this slot the ordinary keys have zero projection on the actual target difference, exactly what their part of the matrix translation above requires. The semi-functional keys absorb their shifts in the fresh masks. For adaptive nominations, fix the adversary tape and a transcript: the translation preserves the prechallenge key replies, hence the nomination and the slot, and its inverse uses the same $u,c,\vec a$ and targets. For the difference of adjacent experiments one may assign output zero to invalid nominations or unused slots. An unused slot contributes identically in both real endpoint experiments since the prechallenge histories have the same law and the challenge targets then coincide. No reduction guesses a channel mask. Summing over the scheduled slots gives the stated bound.

:::

## Limits of the security claims {#security-limits}

Receiver feedback can reveal whether a member reads a chosen target. [Receiver acceptance with feedback](#receiver-feedback) bounds false acceptance when earlier replies distinguish a miss, failure and acceptance. The privacy games exclude receiver responses and delivery metadata.

**Credential lifetime.** A member credential identifies its leaf and verifies publicly against its issuer key. Anyone holding a copy can demonstrate membership and decrypt recorded and future broadcasts addressed to that leaf under the same issuer key. The scheme provides neither forward secrecy nor individual revocation. Puncturable encryption [@GM15] and subset-cover revocation [@NNL01] are the usual routes to each; neither is combined with a hidden target here. Excluding a former member from future group broadcasts requires replacing the issuer key and reissuing credentials to continuing members. Past ciphertexts remain readable. The issuer secret permits issuing any leaf credential and recovering every honest broadcast key under that issuer.

**Certificates.** Sender anonymity is among the holders of keys under one issuer key who send under valid certificates for one arbitrator key. A credential or certificate gives no evidence of how many members share an issuer public key. An issuer assigning a different public key to each member isolates that member. A certificate has no expiry and cannot be withdrawn without replacing the arbitrator key. Requesting one can reveal the requester's issuer ([Certificates in a deployment](#certificate-flow)).

**What a recipient learns.** Acceptance alone authenticates neither the audience list nor the depth. [Gauges: showing reach and origin](#gauges) can establish bounds on the encoded depth and a prefix of the sender's leaf. Without them, [Scope of the policy extensions](#policy-scope) hides which of two candidate prefixes containing its leaf was selected. Other credentials, side information or a tree with a single possible target may narrow the audience. The smallest subtree containing two leaves is the one at their longest common prefix.

**Discovery cost.** Without issuer-routing information, a member tries each applicable credential. Finding a recipient’s messages without trial-decrypting them all is a separate problem [@BLMG21; @LT21].

\newpage

## Pairing Instantiation and Interoperability {#interoperability}

Pairing libraries can agree on every verification equation yet hash different bytes for the same derived point $K$. Interoperability requires a common pairing convention and output encoding for each curve.

The letters $p$, $\chi$, $c$, $\iota$, $\theta$, $\zeta$ and $\varpi$ are local to this section.

### What a pairing library is free to choose {#pairing-conventions}

(KeyEq), $\mathsf{Sig.Verify}$, (V2) and the relations behind $\pi$ use source-group equations or pairing-product identity tests. Two conventions preserve these tests.

* **The representation of the field.** $\mathbb{G}_T$ sits inside $\mathbb{F}_{p^{12}}$, where $p$ is the prime of the curve's base field. The same element has different coefficients in different bases
* **The exponent.** Replacing $e$ by $e^c$, for a constant $c$ prime to $q$, keeps bilinearity and every product equation. The final exponentiation is the expensive half of a pairing, and the fast algorithms for it compute a multiple of the exact exponent

The conventions can give different bytes for $e(G_1,G_2)$. Ethereum’s pairing precompiles expose only the product identity test.

### Where the scheme depends on it {#hash-inputs}

Both $H_\rho$ and $\mathsf{KDF}$ take the encoded $K$ ([Two hashes](#hashes)). If sender and receiver encode $K$ differently, even an addressed receiver may fail the filter or derive a different application key.

The Fiat–Shamir hash uses source-group encodings for the public statement and first messages ([Subtree wire format and decoding](#wire-objects)).

Each curve suite must fix three target-group conventions.

1. Which pairing, including its exact final exponent
2. The basis of $\mathbb{F}_{p^{12}}$
3. The order of the coefficients, and the byte order of each

### BN254 {#bn254}

The curve of Ethereum's precompiles [@EIP196; @EIP197], also called alt_bn128, a Barreto–Naehrig curve [@BN05]. It has one parameter, $\chi = 4965661367192848881$:

* $p = 36\chi^4 + 36\chi^3 + 24\chi^2 + 6\chi + 1$, the prime of the base field
* $q = 36\chi^4 + 36\chi^3 + 18\chi^2 + 6\chi + 1$, the order of the groups

**Security level.** After the tower number field sieve, a 254-bit Barreto–Naehrig curve is estimated at about 100 bits, not the 128 once assumed [@BD17, sec. 5.2; @SKW26]. BLS12-381 is estimated at about 126 bits [@SKW26]. A deployment that needs the higher level uses the BLS12-381 suite.

**Field.** The tower

* $\mathbb{F}_{p^2} = \mathbb{F}_p[\iota] / (\iota^2 + 1)$
* $\mathbb{F}_{p^6} = \mathbb{F}_{p^2}[\theta] / (\theta^3 - (9 + \iota))$
* $\mathbb{F}_{p^{12}} = \mathbb{F}_{p^6}[\zeta] / (\zeta^2 - \theta)$

**Pairing.** Write $e^\circ$ for the reduced optimal ate pairing [@Ver08]: the Miller function raised to exactly $(p^{12} - 1)/q$. The canonical pairing is
$$e = (e^\circ)^c \qquad c = 2\chi\,(6\chi^2 + 3\chi + 1)$$

That is what the final exponentiation by the method of Fuentes-Castañeda, Knapp and Rodríguez-Henríquez computes, as described in [@DG15, sec. 3.5]: a fixed power of a pairing is again a pairing. $c$ has 190 bits and is prime to $q$.

**Encoding.** An element of $\mathbb{F}_{p^{12}}$ is
$$\sum_{k \in \{0,1\}} \sum_{j \in \{0,1,2\}} (a_{k,j} + b_{k,j}\,\iota)\; \theta^j \zeta^k$$

Its encoding is 384 bytes: the twelve coefficients in the order $a_{0,0}, b_{0,0}, a_{0,1}, b_{0,1}, a_{0,2}, b_{0,2}, a_{1,0}, b_{1,0}, \dots, b_{1,2}$, each as 32 bytes, least significant byte first. This is how arkworks serialises what its own pairing returns.

**Three libraries.**

| Library | Field | Exponent | To reach the canonical form |
|--------------------|------------------------------|--------------------|------------------------------------|
| arkworks, `ark-bn254` | The tower | $c \cdot (p^{12} - 1)/q$ | Nothing |
| mcl, curve `BN_SNARK1` | The tower | $c \cdot (p^{12} - 1)/q$ | The byte order |
| `py_ecc` | $\mathbb{F}_p[\varpi] / (\varpi^{12} - 18\varpi^6 + 82)$ | $(p^{12} - 1)/q$ | A change of basis, and raising to $c$ |

`py_ecc` is the outlier in both respects. Its change of basis: $\varpi^6 = 9 + \iota$, and $\varpi^i = \theta^j \zeta^k$ for $i = 2j + k < 6$, so an element $\sum_{i < 12} a_i\, \varpi^i$ has

* $a_{k,j} = a_i + 9\,a_{i+6}$
* $b_{k,j} = a_{i+6}$

**Cost.** The change of basis is six multiplications by 9 and six additions, under 2 microseconds. Raising to $c$ took `py_ecc` 8 milliseconds, against about 200 for one of its pairings. In the other direction, raising to $c^{-1} \bmod q$ took mcl 0.10 milliseconds against 0.30 for a pairing. The sender encodes one derived point per broadcast. A receiver encodes one trial point per distinct credential tried, including misses. Both hashes reuse those bytes.

**Interoperability evidence.**

* `py_ecc` and mcl were run on $e(G_1, G_2)$ and on $e([a]G_1, [b]G_2)$. After the change of basis their values differ, and differ by exactly the exponent $c$
* The Coterie reference implementation’s encoding of $e(G_1, G_2)$ is byte for byte mcl's own value, written in the order above
* arkworks (`ark-bn254` 0.5) was run on $e(G_1, G_2)$ and on three pairs of scalar multiples of the generators. Its compressed serialisation of each pairing equals the reference implementation’s encoding byte for byte. Its source states the multiple $c$ in a comment, and the identity in that comment was checked numerically
* The reference implementation’s encodings of points of $\mathbb{G}_1$ and $\mathbb{G}_2$ equal arkworks' compressed serialisation on the generators, twelve scalar multiples in each group and the identity, with both values of the sign flag occurring in each group
* In mcl, Ethereum’s curve is `BN_SNARK1`. The name `BN254` selects a different curve

**Commitment base.** $H$ is found by try-and-increment from the label $\tau$, which is the suite identifier followed by `/H`. For a counter $k = 0, 1, \dots$

1. $d = \text{SHA-512}(\texttt{coterie/bn254/hash\_to\_g1} \,\|\, \text{len}(\tau) \,\|\, \tau \,\|\, k)$, with the length in two bytes and $k$ in four, both least significant byte first
2. $x$ is the first 48 bytes of $d$ as an integer, least significant byte first, reduced modulo $p$
3. If $x^3 + 3$ is not a square modulo $p$: take the next $k$
4. $y$ is the square root of $x^3 + 3$ whose parity is the lowest bit of the last byte of $d$
5. $H = (x, y)$

$\mathbb{G}_1$ has cofactor one, so every point of the curve is in the group. The search is not constant time, and for a public value it need not be. For the stored suite at $\ell = 2$ it ends at $k = 0$ ([Interoperability checks and stored vectors](#test-vectors)).

### BLS12-381 {#bls12-381}

**Field and encoding.** Use the tower $\mathbb{F}_{p^2}$, $\mathbb{F}_{p^6}$, $\mathbb{F}_{p^{12}}$ with generators $u,v,w$ satisfying
$$u^2=-1,\qquad v^3=1+u,\qquad w^2=v.$$
Write the target-group element as $\sum_{k=0}^1\sum_{j=0}^2(a_{k,j}+b_{k,j}u)v^jw^k$. In increasing order of $k$, and within each $k$ in increasing order of $j$, encode $a_{k,j}$ followed by $b_{k,j}$. Each base-field coefficient is its least nonnegative representative in 48 little-endian bytes. The twelve coefficients occupy 576 bytes.

**Pairing convention and evidence.** On the standard generators, arkworks and mcl returned identical encodings of $e(G_1,G_2)$ across all 576 bytes. They also agreed on a pair of scalar multiples of the generators. To recover this convention from the `py_ecc` pairing, raise its output to $-3$ and encode it in the tower basis above. [Interoperability checks and stored vectors](#test-vectors) gives the generator vector. The BN254 comparison with arkworks in [BN254](#bn254) is likewise a measurement.

**Source-group encodings.** The compressed encodings agreed byte for byte with arkworks on the generators and the tested scalar multiples. Points occupy 48 bytes in $\mathbb G_1$ and 96 bytes in $\mathbb G_2$ ([Broadcast costs](#cost)).

**Commitment base.** $H$ is the output of `hash_to_curve` for the suite `BLS12381G1_XMD:SHA-256_SSWU_RO_` of [@RFC9380]. The message is the label, which is the suite identifier followed by `/H`, and the domain-separation tag is `coterie/bls12-381/hash_to_g1`. The backend's routine reproduces the RFC's test vector for the empty message.

### Subtree wire format and decoding {#wire-objects}

The decoder takes the curve and id length $\ell$ as parameters. Each object is a fixed-length concatenation with no embedded type, suite name or length. Coordinates of a point pair occur in index order. Both suites encode a scalar as an integer strictly below $q$ in 32 bytes, least significant byte first, which is how arkworks serialises scalars on both curves.

The fields of each object, in transmission order:

* **Issuer public key**: the $2n+5$ points of the certified vector in [Setup, certification, issuance](#issuance)
* **Arbitrator verification key**: $X_1,\ldots,X_{2n+5}$
* **Certificate**: $Z,Y_1,Y_2$
* **Member credential**: the id as a big-endian integer in $\lceil\ell/8\rceil$ bytes, with unused high bits zero, followed by $\vec K_0,\vec K_1$
* **Member delivery**: $A'_1$, then $\vec C_0,\ldots,\vec C_n$, then $\vec K'_0,\vec K'_1,\vec P,Q_1,\ldots,Q_\ell,S,\pi$
* **Certified broadcast**: the blinded issuer public key and adapted certificate, followed by the delivery starting at $\vec C_0$
* **Subtree proof $\pi$**: $c$, the $2\ell+7$ common responses in the order of [Subtree proof transcript](#subtree-transcript), then, for each bit in order, the first two branch challenges and the five responses in branch order

BN254 has no standard compressed point encoding. The suite uses the compressed form of arkworks:

* A finite point of $\mathbb G_1$ is its $x$ coordinate in 32 bytes, least significant byte first
* A finite point of $\mathbb G_2$, with $x = x_0 + x_1\iota$, is $x_0$ followed by $x_1$, each in 32 bytes, least significant byte first
* $p$ has 254 bits, so the top two bits of the last byte are free. Bit 7 is set when $y$ is the larger of $y$ and $-y$. In $\mathbb G_2$ the comparison is on $(y_1, y_0)$, the coefficient of $\iota$ first
* The identity has bit 6 of the last byte set and every other bit zero
* A decoder rejects anything else, including both flags set and an $x$ not below $p$

BLS12-381 uses the standard compressed encodings of [BLS12-381](#bls12-381), which are those of [@SKW26, sec. 5.3]. Ethereum's precompiles for this curve take uncompressed coordinates [@EIP2537].

A relay forms the member delivery by retaining the first point of the blinded public key and appending the bytes after the certificate. This projection uses no group operations. A checking relay verifies the certified broadcast separately. The decoder checks exact length, canonical representations, curve and subgroup membership, scalar range and id padding. It rejects an issuer public key containing any identity coordinate. No object carries its own length, so an encoder refuses an object made for another id length: a two-bit credential for $10$ packed by a three-bit suite would be read back as $010$. On bytes, $\mathsf{AcceptKey}$ and $\mathsf{AcceptCertificate}$ run when a credential or a certificate arrives, and sending through an arbitrator takes the accepted certificate as its input, so that check cannot be skipped.

On bytes, $\mathsf{Receive}$ first checks total length and decodes the ciphertext. It compares the received bytes for $A'_1$ with the canonical encoding of the point computed from the trial decryption. A mismatch returns a miss immediately, even if the unread suffix is invalid. A match permits reuse of the locally computed point. Only then does it decode the suffix and run $\mathsf{Check}$. The local diagnostic distinguishes a malformed field encountered during decoding, a filter miss, and failure of a statement check. All three return $\bot$ through the encapsulation interface.

The subtree suite identifier is the ASCII string `coterie/v0/<curve>/subtree/l=<l>`, where `<curve>` is `bn254` or `bls12-381` and `<l>` is $\ell$ in decimal without leading zeros. Here `suite` denotes this string.

For the subtree challenge, order the statement points as in [The sender's proof](#sender-proof) (expanding the public key in certified order), then append $M$ as one part, followed by the reconstructed commitments in [Subtree proof transcript](#subtree-transcript). The challenge hash input begins with the ASCII concatenation `coterie/`, the curve name and `/hash_to_scalar`. Append the two-byte length and bytes of the suite's `/proof` label, the four-byte count of all parts, and each part’s four-byte length and bytes, using the canonical encoding for points. An empty $M$ contributes one part of length zero. Lengths and counts are least significant byte first. Interpret SHA-512 of this string as an integer, least significant byte first, and reduce modulo $q$. For $H_\rho$ use the same framing with suffix `/hash_to_nonzero_scalar`, label `suite/H_rho`, and one part, the canonical bytes of $K$. Reduce the digest modulo $q-1$ and add one. The exported key is SHA-256 of the bytes of `suite/KDF`, one zero byte, and the canonical bytes of $K$. The proofs model the challenge and encapsulation hashes as independent random oracles.

**Gauges.** Use the full-field hash-to-scalar framing of [Subtree wire format and decoding](#wire-objects) with label `suite/gauge`. Its parts are the ASCII kind (`no wider` or `at least as wide`), the two-byte little-endian index $i-1$, one coefficient byte ($1,2,0$ for $+1,-1,0$), the ordered statement points and the two coordinates each of $R_0,R_1$. The gauge omits $M$ so it can travel inside the sealed message. Each record starts with one kind byte ($1,2,3$ for lower depth bound, upper depth bound and origin respectively) and the level $k$ in two little-endian bytes, so a record carries a level up to $65535$. A reach record adds two suite scalars (67 bytes total). An origin record adds $\lceil k/8\rceil$ bytes for the prefix in big-endian order with zero high padding, then the one suite scalar $T$ (total $35+\lceil k/8\rceil$ bytes). The origin check uses no hash. The verifier checks all requested records against one accepted statement.

### Interoperability checks and stored vectors {#test-vectors}

The four subtree broadcast vectors at $\ell=2$ use the framed empty tag. The gauge vectors at $\ell=3$ use a non-empty tag. The pairing vectors below use $G_1=(1,2)$ and Ethereum's $G_2$ generator for BN254, and the standard generators for BLS12-381. Each digest covers the entire encoding of $e(G_1,G_2)$.

| Curve and check | Hexadecimal value |
|----------------------|--------------------------------------------------------------------|
| BN254, first 32 bytes | `950e879d73631f5eb5788589eb5f7ef8d63e0a28de1ba00dfe4ca9ed3f252b26` |
| BN254, SHA-256 | `e109983de6d3ff0d8d4e1236dd4d91d2a313d7e7a22e3a15062b6759ad70331c` |
| BLS12-381, first 16 bytes | `b68917caaa0543a808c53908f694d1b6` |
| BLS12-381, SHA-256 | `ff9912603bb02b77bc6ec1deaeddf9d1fee40ac17a781fb13c9c6e7a9f74d22b` |

The commitment base $H$ of each stored suite, in the encoding of [Subtree wire format and decoding](#wire-objects). An implementation can check it before it tries to verify a proof.

| Curve, at $\ell = 2$ | $H$ |
|----------------------|--------------------------------------------------------------------|
| BN254 | `0e225844fd3d89e0a5612fffab8c73362f5ccf645aa1146ebe845bd8eeeedd87` |
| BLS12-381 | `b6410cfa6aedd25a6687dd44769dd95cee92e7f1d78632f51d8a49bae57b179f` `cc69bb8ecc6eae358ebae76638c95a06` |

We checked the subtree transcript on a symbolic pairing group, BN254 and BLS12-381. Two implementations sharing a challenge oracle accepted each other’s proofs for every leaf and depth at $\ell=1,2,3$ (48 cases).

**End-to-end vectors.** Each curve has a [stored vector][!vectors] at $\ell=2$ covering the pairing, encoding and hash derivation. It contains the commitment base, the arbitrator and issuer public keys, certificate, recipient and outsider credentials, full broadcast, member delivery and expected encapsulated key. Leaf $01$ sends to prefix $0$. An implementation must accept the certified broadcast, project it to the stored delivery, recover the stored key for $00$ and return a miss for $10$. The certified broadcast and delivery are respectively 2,592 and 1,792 bytes on BN254, and 3,472 and 2,272 bytes on BLS12-381. Both use the source-group and scalar encodings above, which are byte for byte what arkworks produces.

**Vectors with the blinder given.** A second [stored vector][!vectors] per curve fixes $\rho$ as an input in place of $H_\rho(K)$, so nothing in it depends on the encoding of $\mathbb G_T$. It carries the same keys and certificate, the sender's credential, $\rho$, and the proof witness $(s, \vec\mu, t_1, \dots, t_\ell, \vec f, \vec g)$, with the resulting blinded public key, adapted certificate, certified broadcast and delivery. An implementation can check that the blinded key is $[\rho]\mathsf{mpk}$, that the ciphertext is the encryption of the target under it with $s$, that the witness satisfies relations (a)–(e), that $\mathsf{ArbCheck}$ accepts, and that $\mathsf{Check}$ accepts against $[\rho]\mathsf{mpk}$. $\mathsf{Receive}$ itself returns a miss, since $\rho$ was not derived from the point.

**Vectors with a tag and gauges.** A third [stored vector][!vectors] per curve is a deployment at $\ell=3$ with members $011$, $010$, $000$ and $100$. Leaf $011$ sends one certified broadcast to each depth $0,1,2,3$. Each case lists the members that accept and those that miss, the tag, the certified broadcast, the delivery, the expected key and the blinded public key. The tag is the concatenation of that broadcast's true gauge records in the order listed: every "no wider than" level from $1$ to the depth, every "at least as wide as" level from the depth to $\ell-1$, and the origin at levels $1,2,3$. It is 309 bytes in every case: three reach records of 67 bytes and three origin records of 36. An implementation must accept each delivery and certified broadcast with the stored tag and reject them with any other, including the empty one. For each accepting member every listed gauge must verify against the accepted statement and show the stated kind, level and prefix. Each case also lists six records that must be refused: the reach proofs the same sender made for the statements that are false at that depth, and the three origin records with the last prefix bit flipped and the scalar unchanged. A record that is true of one case must be refused against another. With the blinded public key given, $\mathsf{Check}$ on the delivery and tag and all gauge checks can be run without the encoding of $\mathbb G_T$. The certified broadcast and delivery are respectively 3,168 and 2,240 bytes on BN254, and 4,192 and 2,800 bytes on BLS12-381.

[!vectors]: https://github.com/HarryR/coterie/tree/main/tests/vectors "End-to-end vectors for the Coterie subtree suites"

### Suite conventions {#open-suite-choices}

The pairing-friendly curves draft specifies no $\mathbb G_T$ encoding for either curve [@SKW26, sec. 5]. The two suites fix the pairing convention, field basis and coefficient order to reproduce arkworks and mcl. Each additional curve would need its own conventions.

The BN254 suite uses arkworks’ compressed source-group encodings. Ethereum’s precompiles use uncompressed big-endian coordinates. Scalars are 32 bytes, least significant byte first, in both suites, as arkworks serialises them. Every integer the suites themselves define follows the same order: scalars, the lengths and counts in hash inputs, and the reading of a digest as an integer. The exceptions are fixed elsewhere: the BLS12-381 point encodings and its hash to the curve follow their standards, which are big-endian, and a member's id is a bit string with its first bit in the top bit of the first byte. [Subtree wire format and decoding](#wire-objects) gives the field order and validation rules.

\newpage

## References {.unnumbered}

::: {#refs}
:::

\newpage

## Appendix {#appendix .unnumbered}

\appendix

\renewcommand{\thesubsection}{\Alph{subsection}}

### The modified CGW base scheme {#cgw-transfer}

**Game.** Run $\mathsf{Setup}(n)$ of [Base layer](#base-scheme) and give the adversary the entire public key, including $T$. Before and after a single challenge it may ask for up to $m$ keys in total, each for a vector of its choice in $\mathbb Z_q^n$. It submits two pairs $(\vec x_0,M_0),(\vec x_1,M_1)$ with messages in $\mathbb G_T$. In world $b$ return $(\mathsf{ct},M_b K)$ for $(\mathsf{ct},K)\gets\mathsf{Enc}(\mathsf{mpk},\vec x_b)$. Every queried $\vec y$ must have nonzero inner product with both candidate vectors. Equivalently, terminate with output zero at the first detectable violation in either world. A run that ends without a challenge outputs zero, since its view is identical in the two challenge worlds. The advantage is the absolute difference between the probabilities of output one.

**Theorem (weak attribute hiding of the modified base scheme).** For prime $q>2$, set
$$\begin{aligned}
\delta &= 1-(1-1/q)^{2n+7+m},\\
\eta &= 1-(1-1/q)^4(1-1/(q-1)),\\
p_* &= 1-2/q.
\end{aligned}$$
Let $\epsilon_j$ bound DDH distinguishing advantage in $\mathbb G_j$ at the running time of the adversary plus the polynomial cost of simulating setup, one ciphertext and $m$ keys. Use independent uniform DDH exponents and the same difference-of-probabilities convention. The base-game advantage is at most
$$2\left(\delta+\eta+\frac{\epsilon_2+2m\epsilon_1}{p_*}
                 +\frac{1+2m}{q}\right).$$

We specialize the ciphertext and key hybrids of [@CGW15, Theorem 2 and Fig. 8] to the short-key inner-product encoding. The coordinate form tracks public $T$ and the exceptional events in the two-dimensional sampler.

**Lemma (conditioning a normal base game).** Consider the unconditioned scalar sampler in [Base layer](#base-scheme) with uniform setup entries, one uniform challenge scalar and at most $m$ independent uniform issuance scalars. Resampling to enforce all the nonzero conditions of the specified algorithms changes the probability of any transcript event by at most
$$1-(1-1/q)^{2n+7+m}\ \le\ (2n+7+m)/q.$$

**Proof.** Both coordinates of $\vec a$ are nonzero with probability $(1-1/q)^2$. Given such an $\vec a$, its products with the independent columns of $u$ and the $\omega_i$, and with $\vec k$, are $2+2n+1$ independent uniform scalars. Condition on their being nonzero. The remaining setup test is $(u^\top\vec a)^\top\vec v\ne0$. Its left side is uniform since $u^\top\vec a$ is fixed and nonzero and $\vec v$ is independently uniform. Thus setup succeeds on one draw with probability $(1-1/q)^{2n+6}$. Reserve $m$ issuance scalars before any adaptive queries and draw the challenge scalar independently. All $m+1$ are nonzero with probability $(1-1/q)^{m+1}$. Conditioning on joint success gives the specified normal transcript, including for an adversary that stops early, since unused scalars are independent. Coupling the conditioned and unconditioned draws gives the bound.

**Matching the two directions.** In the unconditioned sampler let $D$ be the event that all four coordinates of $\vec a,\vec v$ are nonzero and $\vec a^\top\vec v\ne0$. Given the coordinate conditions, write
$$\vec a=\lambda(d,1)^\top,\qquad \vec v=\mu(f,1)^\top.$$
The two nonzero slopes and two nonzero scales are independent uniform field elements in $\mathbb Z_q^\times$, by the inverse map taking the ratio and the second coordinate of each column. The normalized columns have the one-column distribution of [@CGW15, sec. 4.1]. Exactly one of the $q-1$ values of $f$ violates $df+1\ne0$ for each $d$. Thus $\Pr[\neg D]=\eta$. For $J(h_1,h_2)=(h_2,-h_1)$, the same dot-product test gives both bases $(\vec a,J\vec v)$ and $(\vec v,J\vec a)$ and ensures $(J\vec a)^\top J\vec v\ne0$.

For each fixed $b$, go from the specified normal game to the unconditioned normal game at cost $\delta$, then to that game conditioned only on $D$ at cost $\eta$. All intermediate hybrids below use this last setup distribution. In particular $u,\omega_i,\vec k$ are independent uniform arrays, and ordinary issuance and challenge scalars range over the whole field. The setup test $\vec a^\top u\vec v\ne0$ and the proof's basis test serve different purposes.

#### Normal to semi-functional ciphertext {#ciphertext-hybrid}

Write $[h]_j$ for coordinatewise encoding in $\mathbb G_j$, and $[h]_T=e(G_1,G_2)^h$ for a scalar exponent. For $\vec x=\vec x_b$ the challenge can be formed from a vector $c$ as
$$\begin{aligned}
\vec C_0&=[c]_2, &\vec C_i&=[(x_i u+\omega_i)^\top c]_2,\\
M_b K&=M_b[\vec k^\top c]_T .
\end{aligned}$$
In a normal challenge $c=z\vec a$. In the semi-functional challenge take $c$ uniformly outside $\operatorname{span}(\vec a)$. On $D$ this is exactly $z\vec a+\hat z J\vec v$ for uniform $z$ and independent uniform nonzero $\hat z$.

Given a DDH tuple $[d]_2,[z]_2,[t]_2$, choose $f,\lambda,\mu$ independently uniform nonzero. Output zero if $[d]_2=0$ or $[f][d]_2=-G_2$. This test passes with probability $p_*$ in both DDH worlds. Given a pass, the setup directions have exactly the law conditional on $D$. Form $[\vec a]_2$ and $[c]_2=\lambda([t]_2,[z]_2)$. The simulator knows $\vec v,\vec k,u,\omega_i$ and can produce $T=\vec k\cdot[\vec a]_2$, all ordinary keys, every challenge component and its message mask by pairing with $G_1$. When $t=dz$ the challenge is normal. For independent $t$, $c$ is uniform in the plane and lands on the excluded line with probability $1/q$. The transition therefore costs at most $\epsilon_2/p_*+1/q$. Division by $p_*$ converts the DDH gap with the common abort into a gap conditional on passing.

#### Computational key hybrids with public $T$ {#key-hybrids}

Keep the semi-functional challenge throughout. Write $a_\perp=J\vec a$, $v_\perp=J\vec v$ and $W_y=\sum_i y_i\omega_i$. An ordinary reply has exponents $(h,\vec k+W_y h)$ with $h=r\vec v$. A semi-functional reply adds $\theta a_\perp$ to the second exponent for a fresh uniform $\theta\in\mathbb Z_q$. Change the replies in issuance order. At the distinguished query, use the following sequence, leaving earlier replies semi-functional and later replies ordinary.

1. Replace $h=r\vec v$ by a uniform vector outside $\operatorname{span}(\vec v)$.
2. Add the fresh mask $\theta a_\perp$ while $h$ is outside the line.
3. Restore $h=r\vec v$, retaining the mask.

**First and third transitions.** Embed a DDH tuple $[f]_1,[r]_1,[t]_1$ in the key group. Sample the other slope $d$ and the two scales as before, testing $f\ne0$ and $df+1\ne0$ in $\mathbb G_1$. On a pass construct $[\vec v]_1$ and $[h]_1=\mu([t]_1,[r]_1)$. The simulator knows $\vec a$ and samples $c$ directly outside its line, so the semi-functional ciphertext has its exact law in both arms. It knows the matrices and $\vec k$, forms the original $T$, and can apply $W_y$ to any encoded $h$. For every other key it multiplies $[\vec v]_1$ by fresh randomness and adds the appropriate mask when required. The real tuple gives a line sample, the random tuple a plane sample. The same abort probability and the $1/q$ line probability give a cost of $\epsilon_1/p_*+1/q$ per transition. The reduction embeds the tuple in a query position, so the queried vector and the challenge may be chosen adaptively. If the position is never reached the adjacent games coincide on that run.

**Middle transition.** Fix the challenge attribute $\vec x$ and the distinguished admissible query $\vec y$. Put $L=a_\perp v_\perp^\top$. For any $\tau\in\mathbb Z_q$ translate the hidden matrices by
$$u\longmapsto u+\tau L,\qquad
  \omega_i\longmapsto\omega_i- x_i\tau L.$$
The public matrix images stay fixed because $L^\top\vec a=0$. All other key replies stay fixed because $L\vec v=0$. The challenge uses only $x_i u+\omega_i$, and $T$ and its message mask depend on the unchanged $\vec k$. At the distinguished key this translation adds
$$-\tau\langle\vec x,\vec y\rangle(v_\perp^\top h)\,a_\perp.$$
Both scalar factors multiplying $-\tau$ are nonzero. Thus translating the matrices can absorb any specified $\theta a_\perp$ in that reply.

For adaptive choices, fix the adversary's coins and a complete admissible transcript. Its query and challenge attributes are now fixed. For each reserved $\theta$, translate by the unique $\tau$ that cancels the added mask. The inverse translation recovers the original coins, and every observed reply stays the same, hence so do the adversary's successive choices. The uniform matrix coins assign the same mass to the transcript in both games. Only admissible completed transcripts contribute to output one. This proves equality in the middle transition even when the distinguished query precedes the challenge.

#### The public component in the statistical transitions {#statistical-hybrids}

Once all replies are semi-functional, fix $\vec a,\vec v$, the published matrix images and $\vec k^\top\vec a$, whose encoding is $T$. Given $h=r\vec v$, the second key exponent is independently uniform on the affine line
$$\{w:\ \vec a^\top w=\vec a^\top\vec k+(W_y^\top\vec a)^\top h\}.$$
Its fresh mask spans the kernel of the functional on the left. Thus all adaptive replies can be sampled using only the fixed data and fresh key coins, even when the query depends on the challenge.

Now fix $c$ outside the line of $\vec a$. The pair $(\vec a,c)$ is a basis. For a uniform matrix $W$, specifying $W^\top\vec a$ leaves $W^\top c$ uniform over the plane. This applies independently to $u$ and each $\omega_i$. Likewise, specifying $\vec k^\top\vec a$ leaves $\vec k^\top c$ uniform over the field. Consequently each challenge component after $[c]_2$ has a fresh independent mask from $\omega_i^\top c$, and the message has an independent target-group mask. The resulting experiment has the same distribution for both challenge bits, including subsequent key replies. This gives the final statistical transitions directly for the published $T$.

For each fixed bit the path to this common experiment has two endpoint conditioning costs, one ciphertext transition, and at most two computational transitions per issued key. The intervening translations and the final masking step preserve the view exactly. Summing these bounds and then applying the triangle inequality across the two challenge bits gives the theorem. Setting $\vec x_0=\vec x_1$ gives message hiding for the same admissible queries.

### Subtree proof transcript {#subtree-transcript}

Work in the classical programmable random-oracle model. Write a list of linear group equations in the form $F(w)=Y$ for a homomorphism from witness scalars into a product of source groups. Use the common equations (a)–(d), collecting all terms involving witnesses on the left. In particular (d) has target $\vec C_n$ and left side $[s](\vec W'_n+\vec P)-([\mu_1]C_{0,1},[\mu_2]C_{0,1})-\sum_i[b_i]\vec C_i$. Use one common response per scalar in the order $s,\mu_1,\mu_2,(b_i)_i,(t_i)_i,f_1,f_2,g_1,g_2$. A vector equation contributes its two coordinates in order.

At each bit take the three branch maps in the displayed order of (e). In each branch include $[s_i]A'_1=C_{0,1}$ as its first equation. The pinned branches have local witnesses $(s_i,t'_i)$, and the unpinned branch has witness $s_i$. The generator $A'_1$ makes the extracted $s_i$ unique across branches and equal to the common $s$. The $Q_i$ equation ties a pinned opening to the common opening under commitment binding. Witness occurrences within a single map share a response. Branch maps have separate challenges and fresh masks. At an accepting statement (V0) and (a) imply $s\ne0$. On an honest issuer class $\vec U'\ne0$, and $q>2$, so the three candidate values $[s](\vec W'_i+[x_i]\vec U')$ for $x_i\in\{-1,0,1\}$ are distinct. At most one branch holds at each bit.

1. For the common map and one true branch at each bit, choose an independent uniform mask $k$ per witness vector and commit with $F(k)$. For each of the other two branches independently choose a uniform challenge $d$ and response vector $z$ and commit with $F(z)-[d]Y$.
2. Hash the suite and proof domain, the ordered statement points, the framed tag $M$ (also when empty), and all commitments (common map first, then bit and branch order) to a uniform field challenge $c$. Use an injective encoding binding the dimensions, groups, points, field scalars and order. Each OR has branch challenges summing to $c$ in the field. Set the selected branch challenge by subtraction. For each real map return $z=k+d w$, using $d=c$ for the common map.
3. Transmit $c$, the common responses, then for each bit the first two branch challenges and the three branch response vectors in order. The verifier recovers each third challenge by subtraction, reconstructs every commitment as $F(z)-[d]Y$, and accepts the proof if recomputing the hash yields $c$. The last unpinned branch omits the next-bit equation. The containing protocol separately applies (V0) and (V2).

**Simulation and extraction.** Completeness follows by linearity. For simulation choose $c$, two independent challenges per bit, and all responses uniformly, reconstruct the commitments, and program the proof hash at that input to $c$. For a true statement these are the honest transcript distributions conditional on a fresh input. The common commitment for the first coordinate of (a) is uniform on the group for $A'_1\ne0$, also when simulating a statement without a witness. With $B$ simulated proofs and at most $Q$ other proof-hash entries overall, the probability of a programming conflict is at most $B(Q+B)/q$. Each conflict can terminate the simulation. The proof hash has a separate domain from $H_\rho$ and the KDF.

Given two accepting proofs with the same statement and reconstructed commitments and different root challenges, subtract the common responses and divide by the challenge difference. At each bit at least one branch challenge differs, since their sums differ. Apply the same operation in any such branch. The resulting scalars solve its local equations and the common equations. If two openings of a pinned $Q_i$ have different messages, their difference gives $\log_{G_1}H$; otherwise their randomness agrees. This yields a common witness on the honest issuer class up to the binding error. For adaptive simulation followed by a fresh forgery, [Restriction soundness](#restriction-soundness) gives the two-run extraction probability and the issuance accounting.

Faust et al. define weak simulation extractability using freshness of the statement–proof pair [@FKMV12, def. 6]. Their Theorem 3 assumes unique responses, while Theorem 2 establishes simulation soundness under quasi-unique responses. Here relation (c) maps four scalars into a single group of order $q$ and has a nontrivial kernel, so responses are not unique.

Coterie requires a fresh *pair* $(\mathsf{stmt},M)$. A different proof for a previously simulated pair falls outside the winning event. Since the hash binds both components, a fresh forgery uses an input that no simulated proof programmed. [Restriction soundness](#restriction-soundness) gives the fork argument for this event under classical oracle access. Extraction uses rewinding. For a different freshness condition based on shared proof prefixes, see [@GOPTT21].

**Cost.** The common map has $2\ell+7$ scalar responses. Each bit adds five responses and two branch challenges. Including $c$, the proof has $9\ell+8$ field elements. Verification reconstructs $3\ell$ commitments in $\mathbb G_1$ and $11\ell+5$ in $\mathbb G_2$ for $\ell\ge1$ (seven $\mathbb G_2$ commitments when $\ell=0$). Count one scalar multiplication for each witness term and one for the challenge times each target in $F(z)-[d]Y$, without sharing products or using simultaneous multiplication. In $\mathbb G_1$ each common opening costs three and the two pinned openings cost two each per bit. In $\mathbb G_2$ the common equations cost $4\ell+19$. The branches cost $22\ell-4$ for $\ell\ge1$, because the last free branch omits its two next-bit equations. The totals are $7\ell$ and $26\ell+15$ for positive length. At length zero there are only the 19 common $\mathbb G_2$ multiplications. There are no pairings in the proof verifier. Key issuance uses the same four exponentiations, and the counts outside $\pi$ in [Broadcast costs](#cost) apply without modification. [Subtree wire format and decoding](#wire-objects) fixes the transcript encoding for BN254 and BLS12-381.
