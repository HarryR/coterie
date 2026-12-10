#!/usr/bin/python3
# The broadcast flow of DRAFTv2.md section 3: the flow of old/flow.py on the second base
# layer (zipe.py), with the strict subtree rule of
# reference/NOTE-subtrees.md: a member may only address subtrees on their own path.
#
# As in old/flow.py and old/blind.py, only the relations are modelled. The arbitrator is handed the
# sender's openings (the `Witness`); each relation marked "sender proves" is a Schnorr-style
# statement over public bases and is not written.
#
# Notation in the comments is DRAFTv2.md's (see the table at the top of zipe.py): lowercase
# scalars, uppercase points, [x]P for a scalar multiple, A, U, W_i, T the public key.
#
# Encoding (Encode in the draft):
#   key         y = (b_1, ..., b_l, 1)
#   ciphertext  x = (x_1, ..., x_l, x_n),  x_i = 0 for don't care, (1 - 2*b_i) to pin bit i to
#               the sender's own value, x_n = number of pinned bits where the sender has a 1
#   <x, y'> = number of pinned bits where receiver y' differs from the sender
from dataclasses import dataclass
from typing import Any, Sequence
from sympy import expand, cancel
from .type3 import G1, pairing, G1Element, G2Element, GTElement
from .common import Scalar, Policy, secret
from .spseq import SPSEQ_SK, SPSEQ_PK, SPSEQ_Msg, SPSEQ_Sig, spseq_keygen, spseq_sign, spseq_verify, spseq_chgrep
from .zipe import (Vec1, Vec2, ZIPE_MSK, ZIPE_MPK, ZIPE_SK, ZIPE_Ciphertext, vec1, pair_vec, scale2, add1, zipe_key_verify,
                  add2, sub2, dot2, zipe_setup, zipe_keygen, zipe_point, zipe_encrypt, zipe_decrypt,
                  zipe_mpk_rerand, zipe_mpk_vector, zipe_mpk_from_vector)

Mask = tuple[bool, ...]     # which bits the sender pins

# Second base for the per-bit commitments in G1, next to the generator G1. A public parameter of the whole
# system (hash-to-curve in practice): nobody knows its discrete log and it is unrelated to
# any issuer's key.
H: G1Element = G1(secret('h'))

# What the arbitrator sees of the sender's key.
# The key's bits are committed twice. In G2, as ONE sum per block of coordinates, because the
# pairing check and "I am a recipient" only ever use the sum. In G1, bit by bit, because the
# per-bit statements need something to open. The proof ties the two to the same bits.
@dataclass
class ZBlindedKey:
    K0: Vec1                # K0 + [d0]G1
    K1: Vec1                # K1 + [d1]G1 + ([mu_1]K0'_1 + [mu_2]K0'_2, 0),  mu = sum of the masks
    P: list[Vec2]           # per block:  sum_{i in block} [b_i]W_i + ([m_1]A_1, [m_2]A_1)
    Q: list[G1Element]      # per bit:    [b_i]G1 + [t_i]H
    S: G2Element            # d1.A - sum [y_i](d0.W_i)  =  f.A + g.(W_n + sum P)

# What the sender keeps
@dataclass
class ZOpening:
    bits: Policy
    blocks: list[range]     # the coordinates each P covers. One block unless a statement needs a partial sum
    m: list[list[Scalar]]   # mu in the draft (not the payload): per block, one fresh scalar for each of the two components of P
    t: list[Scalar]         # per bit, the mask of Q_i
    d0: list[Scalar]
    d1: list[Scalar]

# Stands for the AEAD ciphertext. It opens iff the same key and the same associated data
# are supplied. The associated data is never sent: each side computes it.
# This is stronger than an ordinary AEAD gives against a sender who knows the key (it is a
# committing AEAD). Nothing a member concludes about the sender depends on it: the checks
# after the open are run against the member's own rho*mpk and reject on their own, also
# when the open is replaced by one that accepts anything (review/feedback_checks.py).
@dataclass
class Sealed:
    key: GTElement
    ad: list[Any]           # ad of the draft, as the SENDER computed it: see associated_data

def opens(sealed: Sealed, key: GTElement, ad: list[Any]) -> bool:
    return sealed.key == key and sealed.ad == ad

@dataclass
class ZBroadcast:
    mpk: SPSEQ_Msg          # rho * (the issuer's public key), 2n + 5 elements. For the arbitrator only
    cert: SPSEQ_Sig         # for the arbitrator only
    ct: ZIPE_Ciphertext
    shown: ZBlindedKey
    seal: Sealed

@dataclass
class ZWitness:
    opening: ZOpening
    s: Scalar               # ciphertext randomness

# ad = (rho*mpk, ct, K0', K1', P, Q_1..Q_l, S), flattened. The first part is the one that
# matters most: the receiver supplies its OWN rho*mpk here, not the one on the wire.
def associated_data(M: SPSEQ_Msg, ct: 'ZIPE_Ciphertext', shown: 'ZBlindedKey') -> list[Any]:
    flat: list[Any] = list(M) + ct.C0 + [e for C_i in ct.C for e in C_i]
    flat += shown.K0 + shown.K1 + [e for P_k in shown.P for e in P_k] + shown.Q + [shown.S]
    return flat

# rho is not chosen, it is a hash of the derived point: rho = H(K). Whoever can decrypt can
# recompute it, nobody else can, and it never travels. Modelled as a random oracle, sampled
# lazily: one fresh scalar per distinct point.
_oracle: dict[Any, Scalar] = {}

def H_rho(K: GTElement) -> Scalar:
    point = expand(K.value)
    if not point.is_polynomial():
        point = expand(cancel(point))
    if point not in _oracle:
        _oracle[point] = secret('rho')
    return _oracle[point]

def id_key(bits: Policy) -> list[Scalar]:
    return list(bits) + [1]

# Issue in the draft. The issuer builds the key vector from the id itself and never accepts a
# vector from a member: every key coordinate is a bit and the last is 1. That is an assumption
# of the counting lemma (draft 4.1) which nobody but the issuer can enforce for OTHER members'
# keys. A key outside this shape gives its holder no extra targets, but extra reading power
# (tests/test_flow.py, NonBitKey).
def issue(msk: ZIPE_MSK, bits: Policy) -> ZIPE_SK:
    if any(b_i not in (0, 1) for b_i in bits):
        raise ValueError("an id is a sequence of bits")
    return zipe_keygen(msk, id_key(bits))

# AcceptKey in the draft: what a member does on receipt. The key must be for exactly their own
# id, and must verify against the issuer's public key.
def accept_key(mpk: ZIPE_MPK, key: ZIPE_SK, bits: Policy) -> bool:
    return key.y == id_key(bits) and zipe_key_verify(mpk, key)

# ---- the counting table ----
# Every policy rests on one fact: for an accepted broadcast and an honestly issued key, <x, y'>
# is a COUNT. Each coordinate adds x_i*y'_i plus its branch's share of the constant x_n, and that
# has to be 0 or 1 for a receiver bit of 0 and of 1. A sum of such terms is zero only if every
# term is, so blocks whose tables pass `counts` combine by concatenation (AND).
@dataclass(frozen=True)
class Branch:
    name: str
    coefficient: int        # x_i
    share: int              # what choosing this branch adds to the constant coordinate x_n

    def contributes(self, receiver_bit: int) -> int:
        return self.coefficient*receiver_bit + self.share

def counts(table: Sequence[Branch]) -> bool:
    return all(branch.contributes(bit) in (0, 1) for branch in table for bit in (0, 1))

# The subtree policy, per id bit. Statement (e) lets the sender choose among exactly these.
PINNED_0 = Branch("pinned, sender's bit is 0", coefficient=1, share=0)
PINNED_1 = Branch("pinned, sender's bit is 1", coefficient=-1, share=1)
DONT_CARE = Branch("don't care", coefficient=0, share=0)
SUBTREE_TABLE = (PINNED_0, PINNED_1, DONT_CARE)

def subtree_vector(sender: Policy, pinned: Mask) -> list[Scalar]:
    w: list[Scalar] = [(1 - 2*b_i) if p_i else 0 for b_i, p_i in zip(sender, pinned)]
    return w + [sum(b_i for b_i, p_i in zip(sender, pinned) if p_i)]

# ---- blinded key ----
# check (V2):  e(K1', A) == e(G1, T + S) * e(K0', W_n + sum P)
# sender proves: P and the Q_i open to the same bits (b), and knowledge of f, g with
#       S = f.A + g.(W_n + sum P)                                           (c)
# Four bases, and T is not one of them; without this anyone can solve the check for S.
# Then K0 = K0' + [g]G1, K1 = K1' - [f]G1 - ([mu_1]K0_1 + [mu_2]K0_2, 0) is a key for
# exactly the committed vector: the check above, rearranged, is the key equation for it.

# The mask on a G2 commitment. Each of the two components of P gets its own scalar, on the
# base A_1, so P is uniform whatever the bits are:  mask = ([m_1]A_1, [m_2]A_1).
# Pairing it with K0' gives e([m_1]K0'_1 + [m_2]K0'_2, A_1), which is how K1' absorbs it.
def mask(mpk: ZIPE_MPK, m: Sequence[Scalar]) -> Vec2:
    return [mpk.A[0]*m[0], mpk.A[0]*m[1]]

def mask_T(K0: Vec1, m: Sequence[Scalar]) -> Vec1:
    return [K0[0]*m[0] + K0[1]*m[1], G1(0)]

def mask_sum(ms: Sequence[Sequence[Scalar]]) -> list[Scalar]:
    return [sum(m_i[0] for m_i in ms), sum(m_i[1] for m_i in ms)]

def zkey_blind(mpk: ZIPE_MPK, key: ZIPE_SK, bits: Policy,
               sizes: Sequence[int] | None = None) -> tuple[ZBlindedKey, ZOpening]:
    blocks: list[range] = []
    for size in ([len(bits)] if sizes is None else sizes):
        start = blocks[-1].stop if blocks else 0
        blocks.append(range(start, start + size))
    assert blocks[-1].stop == len(bits)
    m: list[list[Scalar]] = [[secret('m'), secret('m')] for _ in blocks]
    t: list[Scalar] = [secret('t') for _ in bits]
    d0: list[Scalar] = [secret('d'), secret('d')]
    d1: list[Scalar] = [secret('d'), secret('d')]
    y = id_key(bits)
    K0 = add1(key.K0, vec1(d0))
    S = dot2(d1, mpk.A)
    for y_i, WA_i in zip(y, mpk.WA):
        S = S - dot2(d0, WA_i)*y_i
    shown = ZBlindedKey(
        K0=K0,
        K1=add1(add1(key.K1, vec1(d1)), mask_T(K0, mask_sum(m))),
        P=[block_commitment(mpk, bits, block, m_k) for block, m_k in zip(blocks, m)],
        Q=[G1(b_i) + H*t_i for b_i, t_i in zip(bits, t)],
        S=S)
    return shown, ZOpening(bits=bits, blocks=blocks, m=m, t=t, d0=d0, d1=d1)

def block_commitment(mpk: ZIPE_MPK, bits: Policy, block: range, m: Sequence[Scalar]) -> Vec2:
    P = mask(mpk, m)
    for i in block:
        P = add2(P, scale2(mpk.WA[i], bits[i]))
    return P

def committed_Y(mpk: ZIPE_MPK, shown: ZBlindedKey, which: Sequence[int] | None = None) -> Vec2:
    """W_n plus the block commitments (all of them, or the blocks listed)."""
    Y = mpk.WA[-1]
    for k, P_k in enumerate(shown.P):
        if which is None or k in which:
            Y = add2(Y, P_k)
    return Y

def commitments_open(mpk: ZIPE_MPK, shown: ZBlindedKey, o: ZOpening) -> bool:
    """P and the Q_i open to the same bits."""
    return (all(P_k == block_commitment(mpk, o.bits, block, m_k) for P_k, block, m_k in zip(shown.P, o.blocks, o.m))
            and all(Q_i == G1(b_i) + H*t_i for Q_i, b_i, t_i in zip(shown.Q, o.bits, o.t)))

def S_opens(mpk: ZIPE_MPK, shown: ZBlindedKey, o: ZOpening) -> bool:
    """S = f.A + g.(W_n + sum P),  with f = (d1_1 + <d0, mu>, d1_2) and g = -d0."""
    mu = mask_sum(o.m)
    f = [o.d1[0] + o.d0[0]*mu[0] + o.d0[1]*mu[1], o.d1[1]]
    return shown.S == dot2(f, mpk.A) - dot2(o.d0, committed_Y(mpk, shown))

def opens_to(shown: ZBlindedKey, o: ZOpening, i: int, bit: int) -> bool:
    return shown.Q[i] - G1(bit) == H*o.t[i]

def zkey_blind_check(mpk: ZIPE_MPK, shown: ZBlindedKey) -> bool:
    return pair_vec(shown.K1, mpk.A) == pairing(G1(1), mpk.tau + shown.S) * pair_vec(shown.K0, committed_Y(mpk, shown))

# ---- shape of the ciphertext ----
# With C0 = [s]A (a), per id bit the sender proves one of (e):
#   pinned, my bit is 0:  C_i = [s](W_i + U)  and  Q_i = [t_i]H
#   pinned, my bit is 1:  C_i = [s](W_i - U)  and  Q_i - G1 = [t_i]H
#   don't care, and so is the next bit:  C_i = [s]W_i  (and the same for i+1, unless i is
#                                        the last id bit: the constant coordinate is not an
#                                        id bit and is fixed by the relation below)
# The weights are +1 and -1 on a public base, so there is nothing for a sender to choose.
#
# s = 0 makes every branch true at once and the derived point the identity, so the verifier
# also requires C0 not to be the identity.
#
# The constant coordinate is pinned by one more relation, "I am a recipient" (d):
#   sum [b_i]C_i + C_n == [s](W_n + sum P) - ([mu_1]C0_1, [mu_2]C0_1)
# Without it a sender could keep the weights and lie about x_n, which flips who matches.
# It is linear in the witness (b_i, s, mu) only because W_n + sum P is a public element; that is why a
# statement about some of the coordinates needs a P for exactly those coordinates.

def dont_care(mpk: ZIPE_MPK, ct: ZIPE_Ciphertext, i: int, s: Scalar) -> bool:
    return ct.C[i] == scale2(mpk.WA[i], s)

def pinned_0(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, i: int) -> bool:
    return b.ct.C[i] == scale2(add2(mpk.WA[i], mpk.UA), w.s) and opens_to(b.shown, w.opening, i, 0)

def pinned_1(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, i: int) -> bool:
    return b.ct.C[i] == scale2(sub2(mpk.WA[i], mpk.UA), w.s) and opens_to(b.shown, w.opening, i, 1)

def is_recipient(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, which: Sequence[int] | None = None) -> bool:
    """Stated over every committed coordinate, or over the blocks listed."""
    o = w.opening
    ks = range(len(o.blocks)) if which is None else which
    lhs = b.ct.C[-1]
    for k in ks:
        for i in o.blocks[k]:
            lhs = add2(lhs, scale2(b.ct.C[i], o.bits[i]))
    mu = mask_sum([o.m[k] for k in ks])
    rhs = sub2(scale2(committed_Y(mpk, b.shown, ks), w.s), [b.ct.C0[0]*mu[0], b.ct.C0[0]*mu[1]])
    return lhs == rhs

def subtree_statement(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness) -> bool:
    l = len(mpk.WA) - 1
    def free(i: int) -> bool:
        return i >= l or dont_care(mpk, b.ct, i, w.s)
    return (b.ct.C0 == scale2(mpk.A, w.s)
            and commitments_open(mpk, b.shown, w.opening)
            and S_opens(mpk, b.shown, w.opening)
            and is_recipient(mpk, b, w)
            and all(pinned_0(mpk, b, w, i) or pinned_1(mpk, b, w, i) or (free(i) and free(i + 1))
                    for i in range(l)))

# ---- arbitrator ----

def arbitrator_setup(l: int) -> tuple[SPSEQ_SK, SPSEQ_PK]:
    return spseq_keygen(2*(l + 1) + 5)

def arbitrator_certify(ask: SPSEQ_SK, mpk: ZIPE_MPK) -> SPSEQ_Sig:
    return spseq_sign(ask, zipe_mpk_vector(mpk))

def arbitrator_check(apk: SPSEQ_PK, b: ZBroadcast, w: ZWitness) -> str:
    if not spseq_verify(apk, b.mpk, b.cert):
        return "issuer not certified"
    mpk2 = zipe_mpk_from_vector(b.mpk)
    if b.ct.C0[0].is_identity():
        return "empty ciphertext"
    if not zkey_blind_check(mpk2, b.shown):
        return "not a member"
    # TODO in zero knowledge, here checked with the witness in the clear
    if not subtree_statement(mpk2, b, w):
        return "not a subtree containing the sender"
    return "ok"

# ---- member ----
# Members trust the arbitrator only not to drop broadcasts, so a member who can decrypt runs
# the checks too. The arbitrator's certificate tells a member nothing about their own issuer
# (review/malicious_arbitrator.py), so the member does not use it, nor the public key on the
# wire: they recompute rho * mpk from their own issuer's key and the point they derived,
# supply THAT as the associated data, and check the statements against it. An honestly sealed
# broadcast made under anything else fails to open, exactly as one not addressed to them
# does; one built to open anyway fails the checks below, which is what the member relies on.
def member_check(mpk: ZIPE_MPK, key: ZIPE_SK, b: ZBroadcast, w: ZWitness) -> str:
    if b.ct.C0[0].is_identity():
        return "empty ciphertext"
    K = zipe_decrypt(key, b.ct)
    mine = zipe_mpk_rerand(mpk, H_rho(K))
    if not opens(b.seal, K, associated_data(zipe_mpk_vector(mine), b.ct, b.shown)):
        return "AEAD error"
    if not zkey_blind_check(mine, b.shown):
        return "not a member"
    # TODO in zero knowledge, as for the arbitrator
    if not subtree_statement(mine, b, w):
        return "not a subtree containing the sender"
    return "ok"

# ---- sender ----

def sender_broadcast(mpk: ZIPE_MPK, cert: SPSEQ_Sig, key: ZIPE_SK, bits: Policy, x: Sequence[Scalar],
                     sizes: Sequence[int] | None = None) -> tuple[ZBroadcast, ZWitness, GTElement]:
    z = secret('z')                                 # the randomness relative to the issuer's own key
    K = zipe_point(mpk, z)
    rho = H_rho(K)
    M2, cert2 = spseq_chgrep(zipe_mpk_vector(mpk), cert, rho)
    mpk2 = zipe_mpk_from_vector(M2)
    s = z/rho                                       # so that a ciphertext under rho*mpk derives the same K
    ct, derived = zipe_encrypt(mpk2, x, s)
    assert derived == K
    shown, opening = zkey_blind(mpk2, key, bits, sizes)
    seal = Sealed(key=K, ad=associated_data(M2, ct, shown))
    return ZBroadcast(mpk=M2, cert=cert2, ct=ct, shown=shown, seal=seal), ZWitness(opening=opening, s=s), K

def agrees(a: Policy, b: Policy, pinned: Mask) -> bool:
    return all(a_i == b_i for a_i, b_i, p_i in zip(a, b, pinned) if p_i)
