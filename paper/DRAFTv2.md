---
subtitle: Draft v2
abstract: |
  We study broadcast encryption for a group whose members are the leaves of a
  binary tree. A sender chooses a subtree on the path from its own leaf to the
  root. The goal is to let a hub verify that choice while hiding the sender,
  the target subtree, and which certified issuer supplied the sender's key.
  The construction combines zero-inner-product predicate encryption with a
  rerandomizable issuer certificate. Members trial-decrypt each broadcast and
  verify the sender's authorization against their own issuer's public key.
  We give the construction, its costs, symbolic checks, and proof sketches.
  The sender's zero-knowledge proof is specified as a relation. Its protocol
  and the security reductions remain open.
---

# Hidden-target broadcast with restricted senders and an issuer-blind arbitrator

## 1. Setting

Members are the leaves of a binary tree. An id is $\ell$ bits $\vec{b} = (b_1, \dots, b_\ell)$ read from the root.

| Role | Does | Must not learn |
|---------------|--------------------------------------------|--------------------------------------|
| **Arbitrator** | Certifies issuers. Runs $\mathsf{ArbCheck}$ on each broadcast. Off-chain, e.g. a messaging hub. | Which issuer, which member, which subtree |
| **Issuer** | Runs setup once, then issues each member a key. A contract inside a TEE, limited to $\mathbb{G}_1$ after setup. | Which member of the addressed subtree sent a broadcast. It holds the master secret, so it can read everything and see every target |
| **Sender** | A member. Addresses a subtree they belong to, and proves so. | — |
| **Receiver** | A member. Trial-decrypts every broadcast, and can tell from one element of it whether it was for them and made under their issuer's key. If so, runs $\mathsf{Check}$ themselves, and derives the key. | The sender. The subtree's depth, for which there is generic evidence only (4.3) |

Goals:

1. **Addressing.** A broadcast encapsulates a key, and a receiver recovers it iff they are in the addressed subtree. The scheme carries no payload: what is encrypted under the key is up to the application
2. **Hidden target.** Nobody learns the target beyond what their own decryption attempt tells them
3. **Restricted senders.** A broadcast gets past the arbitrator, and is accepted by a member who can read it, only if the target is a subtree on the sender's own path: depth 0 is the whole group, depth $\ell$ is the sender alone. A sender cannot address a neighbouring subtree
4. **Opaque sender.** A broadcast does not identify its sender among the members of the addressed subtree, to anyone
5. **Opaque issuer.** The arbitrator learns that the issuer is one it certified, not which

Accepted: every member can recognise broadcasts made under their own issuer, including ones not addressed to them (5.1).

**Trust.** Members trust the arbitrator for one thing: not to drop broadcasts. They do not rely on its check. A member who can read a broadcast runs the checks again, against their own issuer's key (3.5). The arbitrator's check serves the arbitrator: it decides which issuers may use the hub, and it keeps invalid broadcasts from reaching members at all.

## 2. Building blocks

**Notation.**

- $e: \mathbb{G}_1 \times \mathbb{G}_2 \to \mathbb{G}_T$ is a Type-3 pairing of prime order $q$; the prime of the curve's base field plays no part until section 8, where it is $p$
- $\mathbb{G}_1$ and $\mathbb{G}_2$ are written additively, with generators $G_1$ and $G_2$; $\mathbb{G}_T$ is written multiplicatively
- Scalars are in $\mathbb{Z}_q$. A superscript on it is always a shape: $\mathbb{Z}_q^2$ is pairs of scalars, $\mathbb{Z}_q^n$ vectors of length $n$, $\mathbb{Z}_q^{2 \times 2}$ matrices
- $\mathbb{Z}_q^\times$ is the non-zero scalars
- $r \xleftarrow{\$} \mathcal{D}$ means $r$ is sampled uniformly at random from the set $\mathcal{D}$
- Lowercase letters are scalars, or vectors and matrices of scalars. Uppercase letters are points, or vectors of points. The secret $\vec{a}$ and its image $\vec{A} = [\vec{a}]G_2$ share a letter on purpose. Otherwise a capital and a lowercase of the same letter are unrelated: $S$ and $s$, $Z$ and $z$, $T$ and $t_i$
- A vector carries an arrow, whatever its length: $\vec{a} \in \mathbb{Z}_q^2$ is a pair of scalars, $\vec{x} \in \mathbb{Z}_q^n$ has $n$ entries, $\vec{A} \in \mathbb{G}_2^2$ is a pair of points. Components are written without the arrow, $a_1, a_2$ and $A_1, A_2$. For a vector that already has an index the component index comes second: $C_{0,1}$ is the first component of $\vec{C}_0$
- $u$ and $\omega_i$ are $2 \times 2$ matrices of scalars and carry no mark. $u^\top$ is the transpose, $u^\top \vec{a}$ a matrix times a vector, and $\vec{a}^\top u\, \vec{v}$ a scalar
- $[r]R$ is the point $R$ multiplied by the scalar $r$. With a vector on either side it is taken componentwise: $[\vec{r}]R = ([r_1]R, [r_2]R)$ and $[r]\vec{R} = ([r]R_1, [r]R_2)$
- For pairs, $\vec{r} \cdot \vec{R}$ is the point $[r_1]R_1 + [r_2]R_2$. $\langle \vec{x}, \vec{y} \rangle$ is the inner product of two vectors of scalars, a scalar
- For pairs $\vec{L} \in \mathbb{G}_1^2$ and $\vec{R} \in \mathbb{G}_2^2$, $e(\vec{L}, \vec{R}) = e(L_1, R_1) \cdot e(L_2, R_2)$
- $0$ is the identity of $\mathbb{G}_1$ or $\mathbb{G}_2$ where a point is expected. For $K \in \mathbb{G}_T$, $K^s$ is the $s$-th power
- A prime marks the sender's re-randomised or blinded version of something: $\mathsf{mpk}'$ and its components $\vec{A}'$, $\vec{U}'$, $\vec{W}_i'$, $T'$; the certificate $\sigma'$; the key $\vec{K}_0'$, $\vec{K}_1'$
- $n = \ell + 1$ in sections 2 to 5. Sections 6.1 and 6.2 use longer vectors and give their own $n$
- $\mathsf{F}(\text{inputs}) \to \text{outputs}$ is an algorithm. "$\to X$ or $\bot$" means it either outputs $X$ or stops and rejects

### 2.1 Base layer

The weakly attribute-hiding zero-inner-product scheme of Chen, Gay, and Wee [@CGW15, Appendix C], instantiated under SXDH (the paper's parameter set to 1)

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

Steps 3 and 9 almost never fire. Step 3 is what makes the "iff" under $\mathsf{Dec}$ exact; step 9 is what $\mathsf{Sig.Verify}$ will insist on (2.3)

**$\mathsf{KeyGen}(\mathsf{msk}, \vec{y}) \to \mathsf{sk}$**, for $\vec{y} \in \mathbb{Z}_q^n$

1. $r \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $\vec{K}_0 = [\vec{v} r]G_1$
3. $\vec{K}_1 = [\vec{k} + (\sum_i y_i \omega_i)\, \vec{v} r]G_1$
4. $\mathsf{sk} = (\vec{y}, \vec{K}_0, \vec{K}_1)$

Four exponentiations in $\mathbb{G}_1$. $r$ has to be fresh for every key (4.5), and non-zero: with $r = 0$ the key is $[\vec{k}]G_1$ and decrypts everything

**$\mathsf{Enc}(\mathsf{mpk}, \vec{x}; s) \to (\mathsf{ct}, K)$**, for $\vec{x} \in \mathbb{Z}_q^n$ and randomness $s \in \mathbb{Z}_q^\times$

1. $\vec{C}_0 = [s]\vec{A}$
2. $\vec{C}_i = [s]([x_i]\vec{U} + \vec{W}_i)$ for $i = 1, \dots, n$
3. $\mathsf{ct} = (\vec{C}_0, \vec{C}_1, \dots, \vec{C}_n)$
4. $K = e(G_1, T)^s$

$K$ is the derived point

**$\mathsf{Dec}(\mathsf{sk}, \mathsf{ct}) \to \hat{K}$**

1. $\vec{C}_y = \sum_i [y_i]\vec{C}_i$
2. $\hat{K} = e(\vec{K}_1, \vec{C}_0) \cdot e(\vec{K}_0, -\vec{C}_y)$

$\mathsf{Dec}$ always outputs a point and never rejects. For a ciphertext made with $\vec{x}$ and $s$, and a key made with $\vec{y}$ and $r$:

$$\hat{K} = K \cdot e(G_1, G_2)^{-s\, r\, \langle \vec{x}, \vec{y} \rangle\, \vec{a}^\top u\, \vec{v}}$$

$s$, $r$ and $\vec{a}^\top u\, \vec{v}$ are non-zero by $\mathsf{Enc}$, $\mathsf{KeyGen}$ and $\mathsf{Setup}$, so $\hat{K} = K$ iff $\langle \vec{x}, \vec{y} \rangle = 0$ in $\mathbb{Z}_q$. Rejection comes later, in $\mathsf{Receive}$ (3.5)

**Two changes from the paper,** both examined in `reference/NOTE-2015-409.md`:

- The groups are swapped, so keys are in $\mathbb{G}_1$
- The paper publishes $e(G_1, G_2)^{\vec{k}^\top \vec{a}}$ in $\mathbb{G}_T$. Here its preimage $T$ is published in $\mathbb{G}_2$, so that the arbitrator's certificate covers it

**Reading this against the paper.** The authors [@CGW15] use the bracket notation of the matrix-DDH literature, where capitals are matrices of scalars and $[\cdot]_1$, $[\cdot]_2$ lift them into the groups. The names correspond as follows, with the paper's group indices exchanged as above.

| Here | [@CGW15] |
|---|---|
| $\vec{a}$, $\vec{v}$, $\vec{k}$ | $A$, $B$, $\mathbf{k}$ |
| $u$, $\omega_i$ | $U$, $W_i$ |
| $\vec{A}$, $\vec{U}$, $\vec{W}_i$ | $[A]_1$, $[U^\top A]_1$, $[W_i^\top A]_1$ |
| $T$ | not published; the paper has $e(g_1, g_2)^{\mathbf{k}^\top A}$ |
| $\vec{K}_0$, $\vec{K}_1$ | $[Br]_2$, $[\mathbf{k} + (\sum_i y_i W_i) B r]_2$ |
| $[r]G_1$, $[r]G_2$ | $[r]_2$, $[r]_1$ |

### 2.2 A key can be checked against the public key

**$\mathsf{KeyVerify}(\mathsf{mpk}, \mathsf{sk}) \to \mathsf{ok}$ or $\bot$**

1. If $\vec{y}$ does not have $n$ entries: output $\bot$
2. If $e(\vec{K}_0, \vec{U})$ is the identity of $\mathbb{G}_T$: output $\bot$
3. $\vec{W}_y = \sum_i [y_i]\vec{W}_i$
4. If (KeyEq) does not hold: output $\bot$
5. Output $\mathsf{ok}$

$$e(\vec{K}_1, \vec{A}) = e(G_1, T) \cdot e(\vec{K}_0, \vec{W}_y) \tag{KeyEq}$$

(KeyEq) is preserved when the whole public key is multiplied by a scalar

Step 2 lets a member confirm the two non-zero conditions without trusting the issuer's sampling: $e(\vec{K}_0, \vec{U}) = e(G_1, G_2)^{r\, \vec{a}^\top u\, \vec{v}}$, the factor in the exponent under $\mathsf{Dec}$

### 2.3 The arbitrator's certificate

Signatures on equivalence classes [@FHS14], with the groups arranged so the message is a vector $\vec{M} \in \mathbb{G}_2^h$. A signature on $\vec{M}$ can be adapted by anyone to a signature on $[\rho]\vec{M}$, and the adapted signature is distributed like a fresh one.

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
2. If $\prod_i e(X_i, M_i) \ne e(Y_1, Z)$: output $\bot$
3. If $e(Y_1, G_2) \ne e(G_1, Y_2)$: output $\bot$
4. Output $\mathsf{ok}$

**$\mathsf{Sig.Adapt}(\vec{M}, \sigma, \rho) \to (\vec{M}', \sigma')$**, for $\rho \in \mathbb{Z}_q^\times$

1. $\psi \xleftarrow{\$} \mathbb{Z}_q^\times$
2. $\vec{M}' = [\rho]\vec{M}$
3. $Z' = [\psi\rho]Z$
4. $Y_1' = [1/\psi]Y_1$
5. $Y_2' = [1/\psi]Y_2$
6. $\sigma' = (Z', Y_1', Y_2')$

### 2.4 Bit commitments

Pedersen commitments in $\mathbb{G}_1$ on the bases $G_1$ and $H$. $H$ is a public parameter of the whole system, produced by hashing to the curve, so nobody knows its discrete log and it is unrelated to any issuer's key.

**$\mathsf{Commit}(\mathsf{bit}; t) \to Q$**, for $\mathsf{bit} \in \{0, 1\}$ and randomness $t \in \mathbb{Z}_q$

1. $Q = [\mathsf{bit}]G_1 + [t]H$

Perfectly hiding; binding under discrete log in $\mathbb{G}_1$

### 2.5 Two hashes

- $H_\rho : \mathbb{G}_T \to \mathbb{Z}_q^\times$, treated as a random oracle
- $\mathsf{KDF}(K) \to \mathsf{key}$, from a point of $\mathbb{G}_T$ to a key; also a random oracle

The scheme is a key encapsulation. A broadcast carries no payload and there is no AEAD. The sender and the members of the addressed subtree end up with the same $\mathsf{key}$, and nobody else does. $K$ itself is never used as a key, because a candidate for it can be checked against the broadcast (5.8).

Both hashes take the bytes of $K$. How an element of $\mathbb{G}_T$ becomes bytes is the one thing in the scheme that pairing libraries disagree about, and section 8 fixes it.

### 2.6 The sender's proof

A Fiat–Shamir proof over bases that are public in each broadcast, in $\mathbb{G}_2$ for the ciphertext and in $\mathbb{G}_1$ for the bit commitments: equal-exponent proofs, representation proofs, and one three-way OR per id bit. A witness that appears in both groups uses one response for both, which works because the groups have the same order.

The proof is for a statement

$$\mathsf{stmt} = (\mathsf{pk}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P}, Q_1, \dots, Q_\ell, S)$$

a public key followed by every part of the broadcast except $\mathsf{mpk}'$, $\sigma'$ and $\pi$ itself. The relations proved are (a)–(e) of 3.4, over the bases in $\mathsf{pk}$, and the hash covers all of $\mathsf{stmt}$.

- $\mathsf{Prove}(\mathsf{stmt}, \text{witness}) \to \pi$
- $\mathsf{Verify}(\mathsf{stmt}, \pi) \to \mathsf{ok}$ or $\bot$

The sender puts $\mathsf{mpk}'$ in the first place. A verifier puts in the public key it is checking against: the arbitrator takes $\mathsf{mpk}'$ off the wire, a member uses the one they computed (3.5). A proof made over one public key does not verify over another. $\sigma'$ is in no statement, so the hub can drop it on the way to members (6.9), and anyone can re-randomise it without touching $\pi$.

## 3. Construction

### 3.1 Setup, certification, issuance

**$\mathsf{ArbSetup}(\ell) \to (\mathsf{ask}, \mathsf{apk})$**

1. $(\mathsf{ask}, \mathsf{apk}) = \mathsf{Sig.KeyGen}(2n + 5)$

**$\mathsf{IssuerSetup}(\ell) \to (\mathsf{mpk}, \mathsf{msk})$**

1. $(\mathsf{mpk}, \mathsf{msk}) = \mathsf{Setup}(n)$

**$\mathsf{Certify}(\mathsf{ask}, \mathsf{mpk}) \to \sigma$**

1. $\sigma = \mathsf{Sig.Sign}(\mathsf{ask}, \mathsf{mpk})$

Here $\mathsf{mpk}$ is read as its vector of $2n + 5$ elements of $\mathbb{G}_2$, in the order $A_1, A_2$, $U_1, U_2$, $W_{1,1}, W_{1,2}, \dots, W_{n,1}, W_{n,2}$, $T$.

**$\mathsf{Issue}(\mathsf{msk}, \vec{b}) \to \mathsf{sk}$**, for an id $\vec{b} \in \{0,1\}^\ell$

1. $\vec{y} = (b_1, \dots, b_\ell, 1)$
2. $\mathsf{sk} = \mathsf{KeyGen}(\mathsf{msk}, \vec{y})$

The issuer builds $\vec{y}$ from the id itself and never accepts a vector from a member. So every key vector it issues is $\ell$ bits followed by 1, which 4.1 depends on

**$\mathsf{AcceptKey}(\mathsf{mpk}, \mathsf{sk}, \vec{b}) \to \mathsf{ok}$ or $\bot$**, run by the member on receipt, for their own id $\vec{b}$

1. If $\vec{y} \ne (b_1, \dots, b_\ell, 1)$: output $\bot$
2. Output $\mathsf{KeyVerify}(\mathsf{mpk}, \mathsf{sk})$

The member discards the key on $\bot$

### 3.2 Encoding a subtree

**$\mathsf{Encode}(\vec{b}, j) \to \vec{x}$**, for the sender's id $\vec{b}$ and a depth $j \in \{0, \dots, \ell\}$

1. $x_i = 1 - 2b_i$ for $i \le j$, which pins bit $i$ to the sender's bit
2. $x_i = 0$ for $i > j$, which is "don't care"
3. $x_n = \#\{ i \le j : b_i = 1 \}$
4. $\vec{x} = (x_1, \dots, x_\ell, x_n)$

For a receiver whose key vector is $\vec{y} = (y_1, \dots, y_\ell, 1)$, with $y_1, \dots, y_\ell$ the bits of their id:

$$\langle \vec{x}, \vec{y} \rangle = \#\{ i \le j : y_i \ne b_i \}$$

It is zero iff the receiver shares the sender's first $j$ bits. The count is at most $\ell$, and $\ell < q$, so it cannot wrap round to zero in $\mathbb{Z}_q$

Coordinate by coordinate, the sender has three choices at each id bit. The last two columns are what the coordinate contributes to $\langle \vec{x}, \vec{y} \rangle$: $x_i\, y_i$ plus what the choice adds to $x_n$

| Choice at id bit $i$ | $x_i$ | Adds to $x_n$ | Receiver's bit is 0 | Receiver's bit is 1 |
|---|---|---|---|---|
| Pinned, sender's bit is 0 | $1$ | 0 | 0 | 1 |
| Pinned, sender's bit is 1 | $-1$ | 1 | 1 | 0 |
| Don't care | $0$ | 0 | 0 | 0 |

Every entry is 0 or 1. This is the subtree policy's *counting table* (4.1)

### 3.3 Broadcast

**$\mathsf{Broadcast}(\mathsf{mpk}, \sigma, \mathsf{sk}, j) \to (\beta, \mathsf{key})$**, for the sender's issuer's $\mathsf{mpk}$ and its certificate $\sigma$, the sender's key $\mathsf{sk} = (\vec{y}, \vec{K}_0, \vec{K}_1)$, and a depth $j$

1. **Encode**
   - $\vec{b} = (y_1, \dots, y_\ell)$
   - $\vec{x} = \mathsf{Encode}(\vec{b}, j)$
2. **Derive**
   - $z \xleftarrow{\$} \mathbb{Z}_q^\times$
   - $K = e(G_1, T)^z$
   - $\rho = H_\rho(K)$
3. **Re-randomise the issuer**
   - $(\mathsf{mpk}', \sigma') = \mathsf{Sig.Adapt}(\mathsf{mpk}, \sigma, \rho)$
4. **Encrypt**
   - $s = z / \rho$
   - $\vec{C}_0 = [s]\vec{A}'$
   - $\vec{C}_i = [s]([x_i]\vec{U}' + \vec{W}_i')$ for $i = 1, \dots, n$
   - $\mathsf{ct} = (\vec{C}_0, \vec{C}_1, \dots, \vec{C}_n)$
5. **Blind the key**
   - $\vec{d}_0, \vec{d}_1, \vec{\mu} \xleftarrow{\$} \mathbb{Z}_q^2$
   - $t_i \xleftarrow{\$} \mathbb{Z}_q$ for $i = 1, \dots, \ell$
   - $\vec{K}_0' = \vec{K}_0 + [\vec{d}_0]G_1$
   - $\vec{P} = \sum_{i \le \ell} [b_i]\vec{W}_i' + ([\mu_1]A_1',\; [\mu_2]A_1')$
   - $Q_i = [b_i]G_1 + [t_i]H$ for $i = 1, \dots, \ell$
   - $\vec{K}_1' = \vec{K}_1 + [\vec{d}_1]G_1 + ([\mu_1]K'_{0,1} + [\mu_2]K'_{0,2},\; 0)$
   - $S = \vec{d}_1 \cdot \vec{A}' - \sum_{i \le n} [y_i](\vec{d}_0 \cdot \vec{W}_i')$
   - $\vec{f} = (d_{1,1} + \langle \vec{d}_0, \vec{\mu} \rangle,\; d_{1,2})$
   - $\vec{g} = -\vec{d}_0$
6. **Prove**
   - $\begin{aligned}[t]&\mathsf{stmt} = (\mathsf{mpk'}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P},\\ &\qquad Q_1, \dots, Q_\ell, S)\end{aligned}$
   - $\begin{aligned}[t]&\pi = \mathsf{Prove}\big(\mathsf{stmt},\\ &\qquad (s, \vec{\mu}, b_1, \dots, b_\ell, t_1, \dots, t_\ell, \vec{f}, \vec{g})\big)\end{aligned}$
7. **Output**
   - $\begin{aligned}[t]&\beta = (\mathsf{mpk}', \sigma', \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P},\\ &\qquad Q_1, \dots, Q_\ell, S, \pi)\end{aligned}$
   - $\mathsf{key} = \mathsf{KDF}(K)$

What the steps produce:

- **Step 2.** $K$ is computed from the issuer's own public key. $\rho$ is derived and not chosen so that a receiver can recompute it. It is not sent, and it must stay hidden from everyone else: whoever knows $\rho$ gets the issuer's public key as $[\rho^{-1}]\mathsf{mpk}'$
- **Step 3.** $\mathsf{mpk}' = [\rho]\mathsf{mpk}$. From here on a prime on $\vec{A}$, $\vec{U}$, $\vec{W}_i$ or $T$ denotes the component of $\mathsf{mpk}'$
- **Step 4.** $\mathsf{ct}$ is the output of $\mathsf{Enc}(\mathsf{mpk}', \vec{x}; s)$, and equally of $\mathsf{Enc}(\mathsf{mpk}, \vec{x}; z)$, so its derived point is the $K$ of step 2
- **Step 5.** $\vec{P}$ is one commitment to all the id bits, a pair in $\mathbb{G}_2^2$. Each $Q_i$ is $\mathsf{Commit}(b_i; t_i)$, in $\mathbb{G}_1$. $S$ is one element of $\mathbb{G}_2$, and $\vec{f}$, $\vec{g}$ are its representation, used by statement (c)
- **Step 7.** $\beta$ goes to the arbitrator. $\mathsf{key}$ stays with the sender, and is what the members of the addressed subtree will derive

The bits are committed twice because they are used twice. The check (V2) and statement (d) need them in $\mathbb{G}_2$ against the bases $\vec{W}_i'$, but only ever as a sum. The per-bit statements (e) need one commitment per bit, but not on any particular base, so those sit in $\mathbb{G}_1$ at half the size. Statement (b) ties the two together.

### 3.4 Checking a broadcast

Two parties check a broadcast: the arbitrator, and every member who can read it (3.5). They share $\mathsf{Check}$, which is run against a public key $\mathsf{pk}$ of the same shape as $\mathsf{mpk}$. Inside $\mathsf{Check}$, $\vec{A}'$, $\vec{U}'$, $\vec{W}_i'$ and $T'$ are the components of that $\mathsf{pk}$

**$\mathsf{Check}(\mathsf{pk}, \beta) \to \mathsf{ok}$ or $\bot$**

1. **(V0)** If $C_{0,1}$ is the identity: output $\bot$
2. **(V2)** If $e(\vec{K}_1', \vec{A}') \ne e(G_1, T' + S) \cdot e\big(\vec{K}_0',\; \vec{W}_n' + \vec{P}\big)$: output $\bot$
3. $\begin{aligned}[t]&\mathsf{stmt} = (\mathsf{pk}, \mathsf{ct}, \vec{K}_0', \vec{K}_1', \vec{P},\\ &\qquad Q_1, \dots, Q_\ell, S)\end{aligned}$
4. **(V3)** If $\mathsf{Verify}(\mathsf{stmt}, \pi) = \bot$: output $\bot$
5. Output $\mathsf{ok}$

**$\mathsf{ArbCheck}(\mathsf{apk}, \beta) \to \mathsf{ok}$ or $\bot$**

1. **(V1)** If $\mathsf{Sig.Verify}(\mathsf{apk}, \mathsf{mpk}', \sigma') = \bot$: output $\bot$
2. Output $\mathsf{Check}(\mathsf{mpk}', \beta)$

$\pi$ is a proof of knowledge of a witness $(s, \vec{\mu}, b_1, \dots, b_\ell, t_1, \dots, t_\ell, \vec{f}, \vec{g})$ for all of the following, with every element taken from $\mathsf{stmt}$.

- **(a)** One $s$ for everything. Nobody can re-use or re-target a broadcast without it
  - $\vec{C}_0 = [s]\vec{A}'$
- **(b)** The commitments open, in both groups to the same bits
  - $\vec{P} = \sum_{i \le \ell} [b_i]\vec{W}_i' + ([\mu_1]A_1',\; [\mu_2]A_1')$
  - $Q_i = [b_i]G_1 + [t_i]H$ for $i = 1, \dots, \ell$
- **(c)** $S$ has a known representation that does not involve $T'$. Without this, anyone can choose $\vec{K}_0'$ and $\vec{K}_1'$ and solve (V2) for $S$, and that $S$ contains $-T'$. With it, the blinded key minus known shifts is a key for the committed vector (4.5, step 5)
  - $S = \vec{f} \cdot \vec{A}' + \vec{g} \cdot (\vec{W}_n' + \vec{P})$
- **(d)** "I am a recipient". This fixes $x_n$; correct weights with a wrong $x_n$ would flip who matches
  - $\sum_{i \le \ell} [b_i]\vec{C}_i + \vec{C}_n = [s]\big(\vec{W}_n' + \vec{P}\big) - ([\mu_1]C_{0,1},\; [\mu_2]C_{0,1})$
- **(e)** The target is a subtree on the sender's path. For each id bit $i$, one of three branches holds. The third is what makes it a subtree and not an arbitrary pattern
  - **Pinned, my bit is 0**
    - $\vec{C}_i = [s](\vec{W}_i' + \vec{U}')$
    - $Q_i = [t_i]H$
  - **Pinned, my bit is 1**
    - $\vec{C}_i = [s](\vec{W}_i' - \vec{U}')$
    - $Q_i - G_1 = [t_i]H$
  - **Don't care, and so is the next id bit**
    - $\vec{C}_i = [s]\vec{W}_i'$
    - $\vec{C}_{i+1} = [s]\vec{W}_{i+1}'$, required only when $i < \ell$

Notes on the statements:

- The weights in (e) are $\pm 1$ on the public base $\vec{U}'$, so a sender has nothing to choose
- The last id bit has no next id bit. The constant coordinate $\vec{C}_n$ is never a don't-care and is fixed by (d) alone
- Statement (c) has four bases. An earlier form allowed any combination of $\vec{A}'$ and all the $\vec{W}_i'$; no attack on that was found, but it does not give the key that step 5 of 4.5 needs
- Statement (d) is linear in the witness only because $\vec{P}$ is a public element: $[s]\vec{P}$ stands in for the products $s\,b_i$. A statement about some of the coordinates therefore needs a $\vec{P}$ for exactly those coordinates (6.2)

### 3.5 Receive, and check

**$\mathsf{Receive}(\mathsf{mpk}, \mathsf{sk}, \beta) \to \mathsf{key}$ or $\bot$**, for the member's own issuer's $\mathsf{mpk}$ and their key $\mathsf{sk}$

1. **Trial-decrypt**
   - $\hat{K} = \mathsf{Dec}(\mathsf{sk}, \mathsf{ct})$
2. **Is it for me?**
   - $\rho = H_\rho(\hat{K})$
   - If $[\rho]A_1 \ne A_1'$: output $\bot$
3. **Recompute the public key**
   - $\mathsf{pk} = [\rho]\mathsf{mpk}$
4. **Check**
   - If $\mathsf{Check}(\mathsf{pk}, \beta) = \bot$: output $\bot$
5. **Output**
   - $\mathsf{key} = \mathsf{KDF}(\hat{K})$

What the steps mean:

- **Steps 1 and 2** run on every broadcast, whether or not it is for the member. $A_1$ is the first element of the member's own issuer's key, and $A_1'$ the first element of the $\mathsf{mpk}'$ in $\beta$. The test costs one exponentiation in $\mathbb{G}_2$ and passes only if the member derived the sender's $K$ *and* the broadcast was made under their issuer's $\vec{A}$. A $\bot$ here does not say which of the two went wrong
- **Step 2 is only a filter.** It is the one place a member reads anything from $\mathsf{mpk}'$, and nothing is concluded from it. Whoever alters $A_1'$ in transit turns a hit into a miss, which dropping the broadcast would also do
- **Step 4** runs the same $\mathsf{Check}$ as the arbitrator, against the member's own $\mathsf{pk}$. This is the step that ties the broadcast to the member's issuer: $\mathsf{pk}$ is in that issuer's class by construction, it is the first entry of the statement the member verifies, and a proof made over any other public key does not verify (2.6)
- The member does not use the rest of $\mathsf{mpk}'$ or $\sigma'$, and does not run (V1)
- (V0) can be run before step 1 to save the pairings

**What each step establishes.** The member's guarantee about the sender is taken from step 4 alone. With step 2 skipped altogether, $\mathsf{Check}$ against the member's own $[H_\rho(\hat{K})]\mathsf{mpk}$ still accepts an honest broadcast for exactly the members of its subtree, and the broadcast of 5.7 for nobody (`review/feedback_checks.py`). So the filter can be wrong in only one direction that matters, a miss, and it exists to make a miss cheap.

The reason the member uses their own $\mathsf{pk}$ at all is in 5.7: the arbitrator's certificate tells a member nothing about their own issuer.

### 3.6 Cost, for $\ell$ id bits

| | |
|-------------------------------|-----------------------------------------------------------------|
| Broadcast before $\pi$ | $4\ell + 16$ elements of $\mathbb{G}_2$ and $\ell + 5$ of $\mathbb{G}_1$. In $\mathbb{G}_2$: $\mathsf{mpk}'$ is $2\ell + 7$, the ciphertext $2\ell + 4$, and $\sigma'$, $\vec{P}$, $S$ are 5 |
| $\pi$ | $O(\ell)$ scalars |
| Arbitrator | $2\ell + 15$ pairings, plus $O(\ell)$ exponentiations in each of $\mathbb{G}_1$ and $\mathbb{G}_2$ for $\pi$ |
| Receiver, every broadcast | 4 pairings and a sum over the ciphertext for $\mathsf{Dec}$, then 1 exponentiation in $\mathbb{G}_2$ for the test against $A_1'$ |
| Receiver, each broadcast they can read | $2\ell + 6$ more exponentiations in $\mathbb{G}_2$ for $\mathsf{pk}$, 5 pairings for (V2), and $\pi$ |
| Issuer, per key | 4 exponentiations in $\mathbb{G}_1$ |
| Issuer, setup | $2\ell + 7$ exponentiations in $\mathbb{G}_2$, once |

A miss costs a member 4 pairings and one exponentiation, whatever $\ell$ is. The rest of $\mathsf{pk}$ is computed only for broadcasts that pass the test. On a hub where most broadcasts are for someone else, that is what keeps a member's work down.

Every exponent of the base layer is a pair, so the public key and the ciphertext are each twice the length of v1's. That is inherent to this framework under SXDH. The bit commitments cost one element of $\mathbb{G}_1$ per bit, which is what brings the whole broadcast down to about 1.5 times v1. Section 6.9 has the byte counts and the alternatives.

\newpage

## 4. Security claims and proof sketches

| Claim | Rests on | Who argues it |
|------------------------|--------------------------------------------|----------------------------|
| 4.2 Sender anonymity | Nothing computational, given that $\pi$ is zero-knowledge | Us; a counting argument |
| 4.3 Hidden target, key secrecy | SXDH. For the key, also random oracles for $H_\rho$ and $\mathsf{KDF}$ | The proof in [@CGW15], if the two changes of 2.1 hold up |
| 4.4 Issuer hiding | DDH in $\mathbb{G}_2$; payload hiding of [@CGW15] and a random oracle, because $\rho$ is derived | Us; the only place DDH is argued directly |
| 4.5 Restriction soundness | Discrete log in $\mathbb{G}_1$ for the bit commitments, payload hiding of [@CGW15], an issuer that uses fresh randomness per key and issues only bit vectors, simulation-extractability of $\pi$. For the arbitrator's view only, certificate unforgeability | Us; least complete |

### 4.1 Correctness

For every sender, every choice of pinned bits and every receiver:

- $\mathsf{ArbCheck}$ outputs $\mathsf{ok}$ exactly when the pinned bits are a prefix
- $\mathsf{Dec}$ outputs the sender's $K$ exactly when the receiver agrees with the sender on every pinned bit
- $\mathsf{Receive}$ outputs the sender's $\mathsf{key}$ exactly when both hold, and $\bot$ otherwise

Model-checked at 2, 3 and 4 id bits: 16, 64 and 256 broadcasts.

"Exactly" relies on the non-zero conditions of 2.1 and on $\ell < q$. The model is symbolic and cannot hit a zero that has probability $1/q$, so those cases are forced by hand in `review/feedback_checks.py`: a key with $r = 0$, and an issuer with $\vec{a}^\top u\, \vec{v} = 0$, each decrypt every target, and $\mathsf{KeyVerify}$ rejects both.

**The counting lemma.** Take a broadcast that $\mathsf{Check}$ accepts against a public key in the class of an honest issuer's $\mathsf{mpk}$, and any key vector $\vec{y}$ that issuer has issued. Then $\langle \vec{x}, \vec{y} \rangle$ is a sum of entries of the policy's counting table, one entry per coordinate. It is an integer between 0 and $\ell$, and it is zero only if every entry is zero.

Who can read a broadcast follows from this alone, for honest and dishonest senders. For an honest sender it is the identity of 3.2. For a dishonest one it needs 4.5, which is what says the ciphertext is made of rows of the table.

Each ingredient has one party who enforces it:

| Ingredient | Enforced by | Where |
|------------------------------|------------------|------------------------------|
| Key coordinates are bits, and the last is 1 | The issuer | $\mathsf{Issue}$. Nobody else can check another member's key |
| A member's own key is for their own id | That member | $\mathsf{AcceptKey}$ |
| Each coefficient is a row of the table, and its sign follows the sender's own bit | The arbitrator, and each member who reads | Statement (e), tied to the key by (b) and (V2) |
| The constant is the sum of what the rows add | The arbitrator, and each member who reads | Statement (d) |
| The public key is the issuer's | Each member who reads | Their own $\mathsf{pk}$ (3.5, 5.7) |
| The count does not wrap | The parameters | $\ell < q$ |

A sender who wants someone outside the target to read has to make the count negative somewhere. There are five ways to try, and each row above closes one:

- A coefficient whose sign is another member's bit
- A constant that is too small
- A doctored public key, which shifts every coefficient (5.7)
- A count that wraps round
- A receiver key that is not bits

The first three are rejected in `tests/test_scheme.py`. A key that is not bits is shown there too: it gives its holder no further targets, because pinned positions force the committed value to be 0 or 1 and (d) fixes the constant, but one such key reads the broadcasts addressed to three different members.

**A policy supplies a table.** The lemma does not depend on the subtree rule. Any block of coordinates with its own menu of choices can be appended to the vector, and the lemma holds for the longer vector, as long as every entry of the block's table is 0 or 1. A sum of counts is zero only if each count is, so blocks combine as AND. Key coordinates are bits in every policy here. That is a deliberate restriction: it makes a policy's obligation a finite table that can be checked by enumeration. 6.1 and 6.2 give their tables.

A block in which the sender chooses coefficients freely has no such table. It would let the sender subtract from the count and cancel a mismatch anywhere else in the vector, so it cannot share a vector with a restricted block.

### 4.2 Sender anonymity

**Claim.** For two members of the addressed subtree, the broadcast is identically distributed, up to the zero-knowledge error of $\pi$. This holds against everyone, including the issuer, the arbitrator and holders of both members' keys.

**Sketch.**

- $\vec{x}$ depends on the sender only through the pinned bits, which the two members share. $\rho$ is a function of the fresh $z$ alone
- $\vec{K}_0'$ is uniform by $\vec{d}_0$. $\vec{P}$ is a pair whose two components each carry their own mask on the generator $A_1'$, so $\vec{P}$ is uniform whatever the bits are. Each $Q_i$ is uniform by $t_i$. $\vec{K}_1'$ is uniform by $\vec{d}_1$. $S$ is then the unique solution of (V2)
- $\pi$ is zero-knowledge

**Evidence.** In `experiments/testability.py`, an adversary holding both candidates' keys and the whole broadcast has the same testable relations in both worlds. The same holds when they are recipients, and so also hold the derived point and $\rho$

**Gap.** Depends on $\pi$ being written as a zero-knowledge proof for exactly the statements of 3.4.

### 4.3 Hidden target, key secrecy, and the derived point

Three questions with three different answers. In all of them the adversary holds any set of keys from the issuer, as long as none of them can decrypt the broadcasts in question.

**Claims.**

- *Hidden target.* Broadcasts to two candidate subtrees cannot be told apart, when none of the adversary's keys is in either subtree
- *Key secrecy.* The $\mathsf{key}$ of a broadcast cannot be told from a random key, when none of the adversary's keys is in its subtree
- *The derived point.* The adversary cannot compute $K$. Nothing stronger is claimed, and nothing stronger is true: $K$ can be told from a random point by anyone who has $\mathsf{mpk}$, by testing a candidate $K^\star$ against the wire with $[H_\rho(K^\star)]A_1 = A_1'$. The real $K$ passes and any other point fails except with negligible probability (5.8)

**Sketch.**

1. *Remove the sender.* Simulate $\pi$, and produce the blinded key with no key by solving (V2) for $S$. This has exactly the distribution of 4.2
   - $\vec{\eta}_0, \vec{\eta}_1 \xleftarrow{\$} \mathbb{Z}_q^2$
   - $\vec{K}_0' = [\vec{\eta}_0]G_1$
   - $\vec{K}_1' = [\vec{\eta}_1]G_1$
   - $\vec{P} \xleftarrow{\$} \mathbb{G}_2^2$
   - $Q_i \xleftarrow{\$} \mathbb{G}_1$ for $i = 1, \dots, \ell$
   - $S = \vec{\eta}_1 \cdot \vec{A}' - T' - \vec{\eta}_0 \cdot (\vec{W}_n' + \vec{P})$
2. *Hidden target.* Play the attribute-hiding game of [@CGW15] (its section 7.1) with the two target vectors, and with the identity of $\mathbb{G}_T$ as the message in both worlds. The challenger returns a ciphertext $\mathsf{ct}$ under $\mathsf{mpk}$ for one of the two vectors, and the message masked by the derived point, which is $K$ itself. The reduction then does what a sender does, and uses step 1 for the rest
   - $\rho = H_\rho(K)$
   - $(\mathsf{mpk}', \sigma') = \mathsf{Sig.Adapt}(\mathsf{mpk}, \sigma, \rho)$
3. *Key secrecy.* The same game with one target vector and two messages: the identity, and a uniform point $R$ of $\mathbb{G}_T$. The challenger returns $\mathsf{ct}$ and a point $K^\star$ that is $K$ or $K \cdot R$. The reduction builds the broadcast from $K^\star$ as in step 2 and gives the adversary $\mathsf{KDF}(K^\star)$ as its key. With $K^\star = K$ that is a real broadcast with its real key. With $K^\star = K \cdot R$, $\rho$ and the key both come from a point that is independent of $\mathsf{ct}$. With $H_\rho$ and $\mathsf{KDF}$ as random oracles, and as long as the adversary queries neither $K$ nor $K \cdot R$, that is distributed as a real broadcast next to an independent random key: in both, $\rho$ is a uniform scalar unrelated to the rest of the view. It can only guess $K \cdot R$, and querying $K$ is step 4
4. *The derived point.* An adversary that computes $K$ tells $K$ from $K \cdot R$ in step 3
5. *Invoke [@CGW15].* Adaptive security and weak attribute hiding, for any number of keys

In step 2 the challenge ciphertext is already the broadcast's ciphertext, because $\mathsf{Enc}(\mathsf{mpk}, \vec{x}; z)$ and $\mathsf{Enc}(\mathsf{mpk}', \vec{x}; z/\rho)$ are the same thing (3.3). The reduction never learns $z$ and does not need it. Its output is distributed exactly as a broadcast to one of the two targets, so nothing is asked of $H_\rho$ or $\mathsf{KDF}$ there, and no oracle is programmed in either step.

Pooled keys do not help: that is part of what the paper proves.

**Gaps.**

- Steps 2 and 3 are conditional on the theorem of [@CGW15] holding for the scheme as changed in 2.1, and on the simulator for $\pi$. Step 3 is argued, not written
- The paper's guarantee excludes keys that decrypt. What a receiver *in* the subtree learns about its depth is therefore not covered by the proof. In the generic check, receivers who are in both candidate subtrees cannot tell depth 1 from depth 2 given the derived point, alone or two together (`review/hide_checks.py`), and a single one still cannot when also given $\rho$ (`experiments/testability.py`). A receiver who is only in the shallower one can, by whether it decrypts, which it is entitled to
- Goal 4 against receivers leans on that. In a subtree of depth $\ell - 1$ the only other member is the sender's sibling, so 4.2 says nothing there; the sibling fails to identify the sender only because it does not learn the depth
- The two changes of 2.1 have been checked against the paper lemma by lemma, and no step fails. In every reduction the simulator chooses the master secret itself and holds $\vec{A} = [\vec{a}]G_2$, in the ciphertext group, so it can compute $T$; anything an adversary does with $T$ could be done inside the paper's own reductions. The last step shifts $\vec{k}$ along the direction orthogonal to $\vec{a}$, which leaves $T$ unchanged, and nothing else published depends on the shift. The swap puts DDH in $\mathbb{G}_2$ under the ciphertext step (the paper's Lemmas 5 and 12) and DDH in $\mathbb{G}_1$ under the key steps (Lemmas 6, 8, 13, 15). The paper omits the proof of its Lemma 2, so that one case is argued and not read. This is a review, not a written proof
- $\vec{a}$ and $\vec{v}$ are sampled uniformly here, not from the paper's distribution; its Remark 2 covers that. The paper's game has one challenge; many broadcasts need the usual hybrid, which works because the reduction can build every other broadcast itself
- Chosen-plaintext only. Receivers' reactions are not treated as a decryption oracle, by decision

### 4.4 Issuer hiding

**Claim.** For two honest certified issuers with the same $\ell$, a broadcast under one is indistinguishable from a broadcast under the other, for an adversary holding no key from either, including an honest-but-curious arbitrator.

**Sketch.** Remove the sender as in 4.3. Replace $[\rho]\mathsf{mpk}$, in every broadcast of that issuer, by independent uniform vectors. That is telling a rank-1 matrix $(\mathsf{mpk}, [\rho_1]\mathsf{mpk}, [\rho_2]\mathsf{mpk}, \dots)$ from a random one, which follows from DDH in $\mathbb{G}_2$ because an honest $\mathsf{mpk}$ is a uniform vector of $2n + 5$ elements. Each certificate becomes a fresh signature on its vector, and the ciphertext and simulated blinded key are computed from it.

**Evidence.** Same testable relations in both worlds with no key held, also for an arbitrator who knows its signing key, and also for linking two broadcasts to one issuer (`review/hide_checks.py`). Different with a key from one issuer, which is the accepted leak.

**Gaps.**

- $\rho = H_\rho(K)$ is not independent randomness. To an adversary who cannot derive $K$ it is uniform unless they query the oracle at $K$, which means computing $K$ (4.3, step 4). So this claim also rests on 4.3 and on the random oracle. Argued only
- A malicious arbitrator would have to prove knowledge of its signing key
- The vector length reveals $\ell$

### 4.5 Restriction soundness

**Claim.** An adversary holds keys from an honest issuer and has seen honest broadcasts of its choosing. It outputs a broadcast the arbitrator accepts, with $\mathsf{mpk}'$ in that issuer's class, whose statement $\mathsf{stmt}$ (2.6) is not the statement of any honest broadcast it has seen. Then the ciphertext encodes, as in 3.2, a subtree at some depth on the path of an id $\vec{b}$ for which the adversary holds a key.

**Why a fresh statement.** Without that condition the claim fails for a trivial reason: a party with no key can forward an honest broadcast, and forwarding is what the hub is for. Freshness cannot be over the bytes of $\beta$, because anyone can re-randomise $\sigma'$ and it is outside the proof. It is over $\mathsf{stmt}$, which is exactly what the proof's hash covers. An honest broadcast with a new $\sigma'$ has the same statement and does not count. Any other change, to $\mathsf{mpk}'$, the ciphertext or the blinded key, gives a new statement, and the claim is that a proof for it takes a key (5.9)

**Sketch.**

1. *Certified class.* By unforgeability of the certificate
2. *Extract* from the proof of the fresh statement: $s$, $\vec{\mu}$, the $b_i$ and $t_i$, and $\vec{f}, \vec{g}$. $s \ne 0$ by (V0)
3. *Shape.* With $s \ne 0$, (a) and (e) force each $\vec{C}_i$ to be one of three values, with the pinned bits equal to the committed bits and the pinned positions a prefix. Opening a $Q_i$ two ways gives the discrete log of $H$. (b) is proved with one response per $b_i$ across both groups, so the bits extracted for $\vec{P}$ are the bits in the $Q_i$
4. *Constant.* (d) then forces $x_n$
5. *Membership.* Undo the blinding with the extracted values:
   - $\vec{y} = (b_1, \dots, b_\ell, 1)$
   - $\vec{K}_0 = \vec{K}_0' + [\vec{g}]G_1$
   - $\vec{K}_1 = \vec{K}_1' - [\vec{f}]G_1 - ([\mu_1]K_{0,1} + [\mu_2]K_{0,2},\; 0)$

   Then (V2) with (b) and (c) is exactly (KeyEq) for $(\vec{y}, \vec{K}_0, \vec{K}_1)$. Any triple satisfying (KeyEq) decrypts every ciphertext whose $\vec{x}$ is orthogonal to its $\vec{y}$. If the adversary holds no key for $\vec{y}$, choose $\vec{x}$ orthogonal to $\vec{y}$ and to none of the vectors it does hold keys for; one exists because distinct vectors of the form $(\vec{b}, 1)$ are never parallel. The extracted triple then decrypts a challenge that none of the adversary's keys may, against payload hiding of [@CGW15]

**Gaps.**

- Step 5 is an outline of a reduction, not a written one. It inherits the gaps of 4.3. A generic check found no way to pass with no key, with one key for another id, or with three pooled keys, at 2 id bits (`review/membership_generic.py`), with spot checks at 3 that are not in the script
- Step 5 needs the issuer to use fresh $r$ for every key. With one $r$ repeated, three keys combine into a valid key for a fourth id and the arbitrator accepts it (`review/membership_concrete.py`). The issuer contract's randomness is an assumption of this claim
- Statement (e) does not force the committed value at a don't-care position to be a bit. Step 5 does, since $\vec{y}$ must be a held key's vector, and the issuer issues only bit vectors. So step 3 is only complete after step 5, and the arbitrator does not need a separate proof that the sender's key is bits. If the issuer did issue a key that is not bits, its holder could still only send to prefixes of the bits it does have; what it gains is reading (4.1)
- Hiding proofs simulate senders, so extraction in step 2 happens next to simulated proofs. That needs simulation-extractability of the OR-composed proof, and it is what makes "fresh statement" the right condition: the extractor works on any accepted statement that no simulated proof was made for
- The game is not written out: which honest broadcasts the adversary may ask for, and the comparison of its output against their statements

**For a member, without trusting the arbitrator.** The claim above is the arbitrator's view, and step 1 is only as good as the arbitrator. A member replaces step 1 by their own computation: they check against $\mathsf{pk} = [\rho]\mathsf{mpk}$, which is in their issuer's class by construction. Steps 2 to 5 then run unchanged with $\mathsf{pk}$ in place of $\mathsf{mpk}'$. What a member concludes from an accepted broadcast: the sender holds a key from the member's own issuer, and the target is a subtree on that sender's path. An arbitrator colluding with a sender cannot change that (`tests/test_scheme.py`, the colluding-arbitrator test). The conclusion uses $\mathsf{Check}$ only; the test in step 2 of $\mathsf{Receive}$ is a filter (3.5). Freshness is as above, over the statement with $\mathsf{pk}$ in first place.

What tells a member that they are in the target is which $\mathsf{pk}$ they check against: it is derived from their own $\hat{K}$. For a member outside the target, $\hat{K}$ is a point the sender cannot compute without that member's key or the master secret. So the sender cannot have proved over the $\mathsf{pk}$ derived from it, and neither the test of step 2 nor $\mathsf{Check}$ passes. Argued only.

## 5. Points of care

### 5.1 Members recognise their own issuer

(KeyEq) holds for any key of the issuer against $[\rho]\mathsf{mpk}$, whatever the target. Accepted. It is why 4.4 excludes key holders. A recipient also learns $\rho$ itself, which tells them nothing beyond this.

### 5.2 The two changes to the base scheme

See 2.1 and 4.3. `experiments/testability.py` includes a deliberately half-swapped control, which it flags.

### 5.3 The constant coordinate

In v1 the last coordinate was free and the sender was a recipient by construction. Here $x_n$ carries meaning, and statement (d) is what pins it.

### 5.4 $S$

(V2) alone is satisfiable by anyone. Statement (c) is load-bearing (`tests/test_scheme.py`, `test_forged_S`). It has to be a proof of knowledge of $\vec{f}$ and $\vec{g}$: in a cyclic group every element is in the span of any base, so as a bare statement it says nothing.

The issuer, knowing $\vec{k}$, can satisfy it without a member key. That is no extra power: the issuer can make itself any key.

### 5.5 Degenerate values

- Identity components in $\mathsf{mpk}'$ make everything trivial; the non-identity checks in (V1) rule them out. They also guarantee that $A_1'$ is a generator, which 4.2 uses
- $H$ must have no known discrete log relative to $G_1$ and no relation to any public key. If a sender knew $\log H$ they could open a $Q_i$ either way and pin a bit to a neighbour's value
- $r = 0$ in a key makes that key decrypt every target, and $\vec{a}^\top u\, \vec{v} = 0$ in an issuer's secrets does the same for all of its keys, with no identity element anywhere in $\mathsf{mpk}$. $\mathsf{KeyGen}$ and $\mathsf{Setup}$ exclude them, and step 2 of $\mathsf{KeyVerify}$ lets a member confirm both (2.1, 2.2)
- $s = 0$ is the counterpart of a problem v1 had with its blinding scalar. Every ciphertext element is then the identity, all three branches of (e) hold at once so any target can be claimed, and $K$ is the identity, so everyone has the encapsulated key. (V0) rules it out; given (a) and $A_1' \ne 0$ it is equivalent to $s \ne 0$. An earlier version of this draft missed it (`review/stmt_subtree_attacks.py`)

### 5.6 Zero knowledge and extraction in one game

As in v1, soundness has to extract from the adversary's proof while honest senders are simulated.

### 5.7 The certificate is the arbitrator's, not the members'

A member who ran $\mathsf{ArbCheck}$ exactly as the arbitrator does could be fooled by an arbitrator colluding with one member. The arbitrator signs a doctored key in which each $\vec{W}_i$ is shifted by $[\delta_i]\vec{U}$, with $\vec{\delta}$ chosen orthogonal to the colluder's key vector. The colluder's real key still satisfies (KeyEq) against it, and every statement holds for a subtree on the colluder's path. Under the real public key, though, the same ciphertext encodes $\vec{x} + \vec{\delta}$. In the model, member $(0,0)$ claims the whole group and reaches exactly $(0,0)$ and $(1,1)$

The certificate says "the arbitrator approved this key". It does not say "this is your issuer's key", and a member cannot test that from the wire, since proportionality of two vectors in $\mathbb{G}_2$ is a DDH question. Hence 3.5: the member recomputes $[\rho]\mathsf{mpk}$ and uses their own copy throughout. The doctored key keeps the issuer's own $\vec{A}$, so the members the attack reaches pass the test in step 2 of $\mathsf{Receive}$. Their $\mathsf{Check}$, against their own $\mathsf{pk}$, then fails, because every statement was proved over the doctored key (`tests/test_scheme.py`; the attack alone is `review/malicious_arbitrator.py`; with the test of step 2 skipped, `review/feedback_checks.py`).

### 5.8 The derived point can be checked

The wire carries $A_1' = [H_\rho(K)]A_1$, so anyone who has $\mathsf{mpk}$ can test a candidate for $K$ (`review/feedback_checks.py`). Two consequences:

- $K$ is never used directly. It goes through $H_\rho$ and $\mathsf{KDF}$ only, and 4.3 claims that $K$ cannot be computed, not that it looks random
- A recipient who passes $K$ to someone holding $\mathsf{mpk}$ gives them the key of that one broadcast, in a form they can verify. It says nothing about any other broadcast and nothing about the recipient's key

### 5.9 Forwarding and replay

A broadcast that is forwarded unchanged, or with only $\sigma'$ re-randomised, is accepted again by the arbitrator and by every member who could read it the first time. The construction does not prevent this and 4.5 does not count it as a break. Recognising a repeat is the hub's job. $\mathsf{stmt}$ is the same each time, so a hash of it identifies the broadcast. This is separate from rate limiting (6.6), which is about new broadcasts.

### 5.10 A sender can widen a broadcast out of band

A receiver whose count is $t = \langle \vec{x}, \vec{y} \rangle$ derives, by the formula of 2.1,

$$\hat{K} = K \cdot E^{-t} \qquad E = e(\vec{K}_0, [s]\vec{U}')$$

In the first design the mismatch landed on a public base, so a receiver at distance $t$ could strip it by guessing $t$. Here $E$ contains the receiver's own hidden $r$, and forming it takes $[s]\vec{U}'$, which nobody but the sender has. A receiver outside the target learns nothing from $\hat{K}$, not even $t$ (4.3), and two of them cannot pool, because each has a different $E$.

The sender does know $s$. If they publish the pair $[s]\vec{U}'$, every member of the issuer can compute their own $E$ and recover $K$ by trying $t = 0, \dots, \ell$, recognising the right one with the test of 5.8 (`tests/test_scheme.py`, `OutOfBandHint`).

- For the subtree policy this gives a sender nothing. Depth 0 already addresses the whole group, and a sender can always pass the key on
- For policies that limit how widely a member may broadcast (6.1, 6.3) it is a way round the limit. It costs one pair in $\mathbb{G}_2$ per broadcast, reveals nothing about the sender's key, and opens the broadcast to members of the issuer only. It does not pass the arbitrator, so it needs a channel of its own. Those policies limit what the hub will carry, not what a sender can leak

### 5.11 What a key encapsulation does not bind

The scheme delivers a key and says nothing about what is sent under it. Every member of the addressed subtree holds the key, so any of them can replace what travels with a broadcast.

- Against the subtree policy this gives them nothing: each of them could have made a broadcast of their own to the same subtree
- It matters once broadcasts are rate limited (6.6). A limit on broadcasts is not a limit on what is sent under one
- An application that needs the sender's proof to cover its payload puts a hash of the payload into $\mathsf{stmt}$. That costs nothing on the wire, since a receiver recomputes the hash

\newpage

## 6. Further directions

Each of these uses the same three kinds of statement the arbitrator already checks: a per-coordinate choice from a small public menu, possibly tied to one committed bit; a linear equation in the ciphertext coefficients; a link between neighbouring coordinates. Proof size stays linear in the number of coordinates. Each one that adds coordinates also has to supply a counting table (4.1).

### 6.1 Broadcast radius set by the issuer (modelled)

The key carries clearance bits $o_1, \dots, o_\ell$ next to the id bits. $o_i = 1$ means "may leave bit $i$ unpinned". The ciphertext puts 0 on the clearance coordinates.

- $\vec{y} = (b_1, \dots, b_\ell,\; o_1, \dots, o_\ell,\; 1)$
- $\vec{x} = (x_1, \dots, x_\ell,\; 0, \dots, 0,\; x_n)$

Two changes to the statements:

- In (e), the don't-care branch for id bit $i$ additionally requires the commitment to $o_i$ to open to 1
- Each clearance coordinate $\ell + i$ gets a fixed statement, with no choice
  - $\vec{C}_{\ell + i} = [s]\vec{W}_{\ell + i}'$

Counting table: a clearance coordinate has one row, coefficient 0, which adds 0 whatever the receiver's clearance bit is. The id bits keep the table of 3.2.

Effect: a junior can address their own team, a manager the department, some members everyone. `experiments/clearance.py`: over 32 broadcasts at 3 id bits the arbitrator accepts exactly the prefixes that leave only cleared bits unpinned. Cost: the vector doubles in length.

### 6.2 An issuer policy and a sender policy together (modelled)

A second block of $w$ coordinates carries channels: bits $\kappa_1, \dots, \kappa_w$ in the key, set by the issuer, and bits $\gamma_1, \dots, \gamma_w$ in the ciphertext, set by the sender.

- $\vec{y} = (b_1, \dots, b_\ell,\; \kappa_1, \dots, \kappa_w,\; 1)$
- $\vec{x} = (x_1, \dots, x_\ell,\; 1 - \gamma_1, \dots, 1 - \gamma_w,\; x_n)$
- $\langle \vec{x}, \vec{y} \rangle = \#\{\text{mismatched pinned id bits}\} + \#\{\text{required channels that are off}\}$

Counting table for a channel coordinate, which adds nothing to $x_n$:

| Choice at channel $j$ | Coefficient | Key bit $\kappa_j = 0$ | Key bit $\kappa_j = 1$ |
|---|---|---|---|
| Off, $\gamma_j = 0$ | $1$ | 0 | 1 |
| On, $\gamma_j = 1$ | $0$ | 0 | 0 |

A sum of two counts is zero only if both are, so a receiver must be in the subtree **and** satisfy the channel rule. Lengths add: $\ell + w + 1$ coordinates.

The sender side composes the same way; for channels the rule is "I may only switch on channels I hold", one two-way OR per channel. `experiments/dual.py`: 32 broadcasts at 2 id bits and 2 channels.

Two points:

- **Direction.** As modelled, a key *requires* channels to be on, so a key with no channel bits reads every channel and holding more bits means seeing less. That gives lateral traffic that members can opt into narrowing, not a private channel. For "only holders read this channel" the test runs the other way: coefficient $\gamma_j$ in the ciphertext and feature $1 - \kappa_j$ in the key. The key coordinate is still a bit and the table still counts. Same cost; both kinds can sit in one vector. Not modelled
- **Recipient statement.** With the requiring direction, a sender who switches on fewer channels than their own key requires cannot read the broadcast back. In `experiments/dual.py` statement (d) covers the id block only. That needs the $\mathbb{G}_2$ commitment split into one sum per block, $\vec{P}_{\text{id}}$ and $\vec{P}_{\text{ch}}$, with (V2) using both and (d) only the first: two more elements of $\mathbb{G}_2$ per extra block

Combining with OR instead of AND multiplies the two tests, which needs products of features in the key. That is where quadratic growth would come from.

### 6.3 Depth limits

"No wider than my depth-$j$ subtree": remove the don't-care branch for the first $j$ bits. "No narrower than depth $j$": remove the pinned branches below it, which forbids singling out one member. "Exactly my team": no choices left, so no OR proofs. Each makes $\pi$ smaller. Not modelled; they only delete branches.

### 6.4 Showing membership of one subtree to another

Separate "whom I address" from "what I show about myself". The target block drops the tie to the sender's bits, so any subtree can be addressed. Separately, the sender opens the first few committed id bits, or proves they equal public values, so the proof shows which subtree they belong to. Receivers learn that prefix and nothing else. This is lateral messaging with a stated origin. Not modelled.

A natural combination with 6.1: cross-subtree addressing only for members holding a given clearance bit.

### 6.5 Mandatory and forbidden recipients

- *A public key vector must be able to read every broadcast.* One equal-exponent statement with public weights. On this base layer an issuer can also hold the key for the all-zero vector, which decrypts everything, so audit access needs no statement
- *A public key vector must not be able to read it.* One inequality proof per excluded vector. Fine for one, impractical for a list

### 6.6 Rate limiting

One broadcast per member per epoch needs a deterministic per-epoch tag that the sender proves is derived from their key, for example by pairing a key element with a hash of the epoch. It looks constructible, needs its own assumption for unlinkability across epochs, and is not worked out. Parked.

### 6.7 Other ways to encode targets

The encodings explored on the old base layer (`old/targets.py`, `old/formulas.py`) are all zero tests, so they carry over:

- *Members as field elements, targets as roots of a polynomial.* Any set of members, in two more coordinates than the set has members; one member in constant size
- *Boolean formulas over id bits.* AND adds, OR multiplies; a formula of degree two needs every product of two bits as a key feature, degree three every product of three, and so on
- *A field element per tree level* instead of a bit, for trees with large fan-out: one coordinate per level. Equality of field elements cannot be tested by counting, so the weights would have to be random, and a sender who picks the weights can make them cancel (`reference/ka1779.py`, check 5). Open whether a sender can be forced to use weights it does not control

For any of them the generic sender statement is (d), "I am a recipient". Shape rules beyond that are per-encoding.

### 6.8 What does not fit

- Counting recipients, except through depth
- Long allow-lists or deny-lists of members
- Anything about the payload
- "Only recipients of broadcast X may reply": not provable to the arbitrator, since the replier does not know X's randomness. Recipients of X could check it if the reply is keyed from X's derived point

### 6.9 Size, and which group the broadcast lives in

The ciphertext grows with the number of coordinates because the target is hidden inside it; no encoding avoids that (`reference/NOTE-literature.md`). Two things shrink what travels without touching the scheme:

- The hub need not forward $\sigma'$ or most of $\mathsf{mpk}'$ to members. A member reads one element, $A_1'$, for the test in step 2 of $\mathsf{Receive}$, computes $[\rho]\mathsf{mpk}$ themselves and does not check the certificate (3.5). What members receive is then $2\ell + 8$ elements of $\mathbb{G}_2$ and $\ell + 4$ of $\mathbb{G}_1$. For this the hash inside $\pi$ must cover $\mathsf{mpk}'$, which members can recompute, but not $\sigma'$. Everything else has to reach members, because they run the checks
- If issuer hiding is not needed for some deployment, $\mathsf{mpk}'$ and the certificate drop out of the broadcast altogether

**Why the ciphertext is in $\mathbb{G}_2$.** Decryption pairs every ciphertext element with a key element. An issuer limited to $\mathbb{G}_1$ produces both key parts in $\mathbb{G}_1$, so the whole ciphertext is in $\mathbb{G}_2$, and the public key with it, because the sender builds one from the other. On BN254 an element of $\mathbb{G}_2$ is twice the size of one of $\mathbb{G}_1$

**What moving it costs** (`experiments/g1broadcast.py`, on the generic check of `experiments/testability.py`):

| Attempt | Result |
|--------------------------------------|----------------------------------------------------------|
| A. Move part of it: $\vec{C}_i$, $\vec{U}$, $\vec{W}_i$ to $\mathbb{G}_1$; $\vec{C}_0$, $\vec{A}$ stay | The policy is testable by anyone with no key: $e(\vec{C}_i, \vec{A})$ against $e([x_i]\vec{U} + \vec{W}_i, \vec{C}_0)$ for a guessed $x_i$. The same shape as the break of the earlier variant c2 (`../checks/c2-public-leak.py`) |
| A. Move only $[\rho]\mathsf{mpk}$ to $\mathbb{G}_1$ | The issuer is testable by anyone who has the issuers' public keys, the arbitrator included |
| B. Exchange everything: the orientation of [@CGW15], keys in $\mathbb{G}_2$ | Same relations as now, nothing given up; one comparison was run and the rest follows by exchanging the names of the groups. The issuer does 4 exponentiations in $\mathbb{G}_2$ per key |
| C. Hand out keys as scalars (defined below). No pairing in decryption, base layer in $\mathbb{G}_1$ only | Sound against one or two keys. Three keys that match nothing recover the derived point; four can test the policy |
| D. Move only the bit commitments | Same relations as before. Adopted; it is the scheme of section 3 |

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
| Section 3 with one commitment per bit in $\mathbb{G}_2$ | $6\ell + 14$ in $\mathbb{G}_2$, 5 in $\mathbb{G}_1$ | $384\ell + 1056$ |
| Section 3, sender to arbitrator | $4\ell + 16$ in $\mathbb{G}_2$, $\ell + 5$ in $\mathbb{G}_1$ | $288\ell + 1184$ |
| Section 3, arbitrator to members | $2\ell + 8$ in $\mathbb{G}_2$, $\ell + 4$ in $\mathbb{G}_1$ | $160\ell + 640$ |
| B, keys in $\mathbb{G}_2$ | about $5\ell + 16$ in $\mathbb{G}_1$, 5 in $\mathbb{G}_2$ | about $160\ell + 830$ |
| C, scalar keys | about $5\ell + 13$ in $\mathbb{G}_1$, 1 in $\mathbb{G}_2$ | about $160\ell + 480$ |

The counts for B and C are estimates of how the rest of the flow would re-form; neither is implemented.

**Reading it.** B is the only way to halve the broadcast with the proof of [@CGW15] intact. It moves cost from every broadcast to once per member, and whether 4 exponentiations in $\mathbb{G}_2$ fit in the issuer contract is a gas measurement not made here. C is the smallest and cheapest, with no pairings for receivers and no group operations for the issuer, but pooled keys open anything again, three of them where v1 needed two, and it leaves the proof of [@CGW15] behind.

\newpage

## 7. Open questions

1. A written proof that the construction of [@CGW15] carries over with $T$ in the ciphertext group and the groups swapped. The lemma-by-lemma review found no failing step; the paper's Lemma 2 is the one case argued without its proof to read
2. Step 5 of 4.5 written out as a reduction to [@CGW15], with extraction
3. Simulation-extractability of the Fiat–Shamir proof with its three-way ORs (see [@FKMV12])
4. What exactly a receiver inside the subtree may learn, as a definition, given the paper's notion excludes them
5. An arbitrator with a maliciously generated signing key, for issuer hiding. Restriction soundness no longer depends on the arbitrator (3.5, 5.7)
6. Overlap with access control encryption [@DHO16] and matchmaking encryption [@AFNV18], neither of which is in `papers/`
7. One $\ell$ for all issuers, fixed by the certificate length
8. The oracle arguments for deriving $\rho$ and the key from $K$, written out: 4.3 step 3 and the gap in 4.4. Hidden target (4.3 step 2) needs none
9. The game for 4.5 written out, with the oracle for honest broadcasts and freshness over $\mathsf{stmt}$
10. The canonical encoding of 8.3 checked against arkworks itself, and the same exercise for a second curve

## 8. Instantiation: the one value that depends on the library

Sections 2 to 5 describe the scheme over any Type-3 pairing. This section is about what an implementation has to fix beyond that. It comes down to one value, and it has to be settled curve by curve.

The letters $p$, $\chi$, $c$, $\iota$, $\theta$, $\zeta$ and $\varpi$ are local to this section.

### 8.1 What a pairing library is free to choose

Every check in the scheme is an equation between products of pairings, or an equation in $\mathbb{G}_1$ or $\mathbb{G}_2$: (KeyEq), the two equations of $\mathsf{Sig.Verify}$, (V2), and the relations behind $\pi$. A pairing-product equation says that some element of $\mathbb{G}_T$ is the identity. Two things leave such a statement unchanged, and libraries use both freedoms.

- **The representation of the field.** $\mathbb{G}_T$ sits inside $\mathbb{F}_{p^{12}}$, where $p$ is the prime of the curve's base field. The same element has different coefficients in different bases
- **The exponent.** Replacing $e$ by $e^c$, for a constant $c$ prime to $q$, keeps bilinearity and every product equation. The final exponentiation is the expensive half of a pairing, and the fast algorithms for it compute a multiple of the exact exponent

So two correct libraries can return different bytes for $e(G_1, G_2)$, and neither is wrong. It is also why the pairing interfaces that have been standardised, Ethereum's precompiles among them, only answer "is this product the identity" and never output an element of $\mathbb{G}_T$.

### 8.2 Where the scheme depends on it

In one place. The derived point $K$ is turned into bytes, and the bytes go into $H_\rho$ and $\mathsf{KDF}$ (2.5). $\rho$ decides $\mathsf{mpk}'$ and everything built on it, and $\mathsf{key}$ is what the scheme outputs. A sender and a receiver whose libraries disagree about $K$ do not interoperate at all: the test in step 2 of $\mathsf{Receive}$ fails on every broadcast.

Nothing else is affected. Every other value is compared inside a group, never serialised and hashed.

A suite, meaning a concrete choice of curve and hashes, therefore has to fix three things about $\mathbb{G}_T$:

1. Which pairing, including its exact final exponent
2. The basis of $\mathbb{F}_{p^{12}}$
3. The order of the coefficients, and the byte order of each

Each of the three is a convention of that curve's implementations, which is why this is done per curve.

### 8.3 BN254

The curve of Ethereum's precompiles, also called alt_bn128. It has one parameter, $\chi = 4965661367192848881$:

- $p = 36\chi^4 + 36\chi^3 + 24\chi^2 + 6\chi + 1$, the prime of the base field
- $q = 36\chi^4 + 36\chi^3 + 18\chi^2 + 6\chi + 1$, the order of the groups

**Field.** The tower

- $\mathbb{F}_{p^2} = \mathbb{F}_p[\iota] / (\iota^2 + 1)$
- $\mathbb{F}_{p^6} = \mathbb{F}_{p^2}[\theta] / (\theta^3 - (9 + \iota))$
- $\mathbb{F}_{p^{12}} = \mathbb{F}_{p^6}[\zeta] / (\zeta^2 - \theta)$

**Pairing.** Write $e^\circ$ for the reduced optimal ate pairing: the Miller function raised to exactly $(p^{12} - 1)/q$. The canonical pairing is

$$e = (e^\circ)^c \qquad c = 2\chi\,(6\chi^2 + 3\chi + 1)$$

That is what the final exponentiation of [@FKR11] computes. $c$ has 190 bits and is prime to $q$.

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

- $a_{k,j} = a_i + 9\,a_{i+6}$
- $b_{k,j} = a_{i+6}$

**Cost.** The change of basis is six multiplications by 9 and six additions, under 2 microseconds. Raising to $c$ took `py_ecc` 8 milliseconds, against about 200 for one of its pairings. In the other direction, raising to $c^{-1} \bmod q$ took mcl 0.10 milliseconds against 0.30 for a pairing. Either way it is paid on one element per broadcast.

**Test vector.** With $G_1 = (1, 2)$ and Ethereum's generator of $\mathbb{G}_2$, the encoding of $e(G_1, G_2)$

- begins `950e879d73631f5eb5788589eb5f7ef8d63e0a28de1ba00dfe4ca9ed3f252b26`
- has SHA-256 `e109983de6d3ff0d8d4e1236dd4d91d2a313d7e7a22e3a15062b6759ad70331c`

**How this was established** (`experiments/gt_encoding.py`).

- `py_ecc` and mcl were run on $e(G_1, G_2)$ and on $e([a]G_1, [b]G_2)$. After the change of basis their values differ, and differ by exactly the exponent $c$
- The package's encoding of $e(G_1, G_2)$ is byte for byte mcl's own value, written in the order above
- arkworks was not run. Its tower and its exponent are read from its source, where the multiple $c$ is stated in a comment; the identity in that comment was checked numerically
- A trap: mcl's curve named `BN254` is a different curve. Ethereum's is `BN_SNARK1`

### 8.4 Test vectors in two tiers

- **Tier 1** takes $\rho$ as an input. It covers keys, ciphertexts, blinded keys and the verdict of every check. None of it depends on how $\mathbb{G}_T$ is represented, so any library can pass it
- **Tier 2** is the encoding of $e(G_1, G_2)^k$ for a few $k$, and the $\rho$ and $\mathsf{key}$ that follow from it

A new implementation can pass tier 1 before it meets the question of this section. Neither tier exists yet beyond the one vector of 8.3.

### 8.5 What is not settled

- Other curves. Each needs the same three decisions, and nothing was measured for any but BN254
- The encodings of $\mathbb{G}_1$ and $\mathbb{G}_2$. They are conventional and are not hashed today, but the Fiat–Shamir hash of $\pi$ will hash them
- A name for the suite that covers the curve, the pairing as fixed here and the hashes, and that prefixes every domain-separation tag, so that two suites cannot be confused

\newpage

## References

::: {#refs}
:::

\newpage

## Appendix A. Draft history and verification

**What changed since `old/DRAFTv1.md`.**

| | v1 | v2 |
|-----------------|------------------------------------|-------------------------------------------|
| Base layer | Inner-product encryption with a blinding scalar (the variant called c3 in `old/`) | Zero-inner-product predicate encryption of [@CGW15], groups swapped |
| Pooled keys | Two keys open anything | Not possible for decryption |
| Who is addressed | Independent policy bits | A subtree of a tree of members |
| Sender rule | Ciphertext bits within the sender's bits | A subtree on the sender's own path |
| Receiver cost | $\ell + 4$ pairings | 4 pairings and 1 exponentiation in $\mathbb{G}_2$ per broadcast; the full check on the ones they can read |
| Who checks the sender | The arbitrator | The arbitrator, and every member who can read the broadcast |
| Issuer cost per key | $\ell + 4$ exponentiations in $\mathbb{G}_1$ | 4 |
| Broadcast size | $3\ell + 11$ in $\mathbb{G}_2$ and 3 in $\mathbb{G}_1$ | $4\ell + 16$ in $\mathbb{G}_2$ and $\ell + 5$ in $\mathbb{G}_1$; about 1.5 times v1 in bytes |

**What has been checked.**

- Every relation in section 3 holds in the symbolic Type-3 model, for every sender, subtree and receiver at 2, 3 and 4 id bits (`tests/test_scheme.py`)
- A generic-group check of what is testable in $\mathbb{G}_T$, on a concrete instance including the whole broadcast (`experiments/testability.py`)
- The same check on each way of moving the broadcast from $\mathbb{G}_2$ to $\mathbb{G}_1$ (`experiments/g1broadcast.py`, section 6.9)
- Four adversarial reviews, one each of the membership step, the statements of 3.4, the two changes to [@CGW15] against the paper's proof, and the hiding claims (scripts in `review/`). They found one break ($s = 0$, see 5.5) and one statement too loose to support its proof step ((c), see 4.5). Both are fixed in this version
- A check of what a member can conclude if the arbitrator colludes with a sender (5.7), and a parity check of sections 2 and 3 against the model, formula by formula (`review/parity_draft_formulas.py`)
- An outside review of the claims. It found no error in the construction and five places where the draft said too much or too little: what is claimed about $K$ (4.3), a freshness condition (4.5), zero cases in correctness (2.1, 2.2), the receiver's cost (3.6), and what the AEAD was relied on for (the AEAD has since been removed: the scheme is now a key encapsulation, 2.5, 3.5). Each is checked in `review/feedback_checks.py` and corrected in this version

The model and the generic checks say nothing about a non-generic attacker. That is section 4, and those are sketches.

**What does not exist.** The zero-knowledge proof $\pi$ of section 3.4 is specified as a list of statements. No protocol is written.

## Appendix B. Map to `sketch/`

This write-up and its build files are in `paper/`; every other path below is relative to `sketch/`. The model is the Python package `coterie`, written to match sections 2 and 3 function by function, on a symbolic pairing group or on BN254. Everything runs from inside `sketch/`: `make pdf` for this document, `make test` for the unit tests, `make checks` for the scripts behind individual claims, `make checks-slow` for the two generic-group checks, `make typecheck`, and `make wheel`.

| File | Covers |
|---------------------------------|---------------------------------------------------------------|
| `coterie/params.py` | The public parameters $\mathsf{pp}$ that every algorithm takes first: the curve, $\ell$, $H$ |
| `coterie/curve/` | The pairing group. `base.py` is the interface, `symbolic.py` the symbolic Type-3 model, `bn254.py` a real curve on `py_ecc`, encoding $\mathbb{G}_T$ as in 8.3 |
| `coterie/zipe.py` | 2.1, 2.2: `setup`, `keygen`, `enc`, `dec`, `key_verify` |
| `coterie/sig.py` | 2.3: `keygen`, `sign`, `verify`, `adapt` |
| `coterie/hashes.py` | 2.5: `h_rho`, `kdf` |
| `coterie/proof.py` | 2.6, 3.4: the statement, the witness, relations (a)–(e), `prove` and `verify`. The proof is a stand-in that carries the witness |
| `coterie/policy.py` | 3.2, 4.1: `encode` and the counting table |
| `coterie/scheme.py` | 3.1, 3.3–3.5: `arb_setup`, `issuer_setup`, `certify`, `issue`, `accept_key`, `broadcast`, `check`, `arb_check`, `receive` |
| `tests/` | Unit tests of the package. On the symbolic curve: `test_zipe.py` (2.1, 2.2), `test_sig.py` (2.3), `test_scheme.py` (3.1–3.5 end to end at 2, 3 and 4 id bits; the forged-$S$, $s = 0$ and colluding-arbitrator tests; issuance, the counting table, a key that is not bits, and the hint of 5.10). On BN254: `test_bn254.py`, a smoke suite that also checks the byte counts of 3.6 and 6.9 |
| `experiments/gt_encoding.py` | 8.3: an element of $\mathbb{G}_T$ in `py_ecc` against mcl, and the canonical encoding |
| `experiments/testability.py` | Generic check of what is testable in $\mathbb{G}_T$ |
| `experiments/g1broadcast.py` | 6.9: the same check on each way of moving the broadcast to $\mathbb{G}_1$ |
| `review/` | The reviewers' scripts: `stmt_subtree_attacks.py` (3.4), `membership_generic.py` and `membership_concrete.py` (4.5 step 5), `cgw_hybrids.py` (4.3), `hide_checks.py` (4.2, 4.3, 4.4), `hide_counts.py` (3.6), `malicious_arbitrator.py` (5.7), `parity_draft_formulas.py` (sections 2 and 3 as written), `feedback_checks.py` (the checkable $K$ of 5.8, the zero cases of 2.1, the member's check with an AEAD that opens anything). Run as `PYTHONPATH=. /usr/bin/python3 review/<file>` |
| `experiments/clearance.py` | 6.1 |
| `experiments/dual.py` | 6.2 |
| `reference/` | Background, not part of the construction. Notes on the papers read (`NOTE-2015-409.md`, `NOTE-2024-1779.md`, `NOTE-2025-662.md`, `NOTE-literature.md`) with their checks (`cgw409.py`, `ka1779.py`, `abpvss662.py`), and the notes on subtree addressing (`NOTE-subtrees.md`, `NOTE-subtree-intuition.md`). Cited in 2.1, 6.7 and 6.9. The notes predate this draft's notation, and file names inside them are relative to `sketch/`. Run as `PYTHONPATH=. /usr/bin/python3 reference/<file>` |
| `old/` | The first design and `DRAFTv1.md` |
