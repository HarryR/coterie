# paper/README.md sections 2.6 and 3.4: the sender's proof.
#
# Two things live here. The relations (a)-(e) as predicates on a statement and a witness, which
# is what the paper states and what other policies recombine. And the proof itself, the
# Fiat-Shamir transcript of the draft's appendix "Subtree proof transcript": `prove`, `verify`
# and `simulate`. A proof is 9l + 8 field elements and verifying it uses no pairing.
#
# `SUBTREE` is the proof system the scheme uses. `opened(relations)` is the stand-in for
# policies whose transcript is not written (experiments/): its "proof" is the witness in the
# clear, so it shows what a verifier would accept and hides nothing.
#
# The bits of the key are committed twice. In G2, as one sum P per block of coordinates,
# because (V2) and "I am a recipient" only ever use the sum. In G1, bit by bit as Q_i, because
# the per-bit statements need something to open. The draft has one block; the functions take
# the blocks explicitly so that policies with several can reuse them (experiments/dual.py).
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Callable, Sequence
from ..hazmat.curve import FieldElement, G1Point, G2Point, Point, Scalar
from ..hazmat.sigma import Equation, first_messages, holds, reconstruct
from ..hazmat.params import Params
from ..hazmat.zipe import MPK, Ciphertext, Vec, Vec1, Vec2, add, dot, scale, sub, total2


@dataclass(frozen=True)
class Statement:
    """stmt = (pk, ct, K0', K1', P, Q_1..Q_l, S): a public key, then every part of the
    broadcast except mpk', sigma' and pi. The sender puts mpk' first; a verifier puts in the
    public key it is checking against."""
    pk: MPK
    ct: Ciphertext
    K0: Vec1
    K1: Vec1
    P: tuple[Vec2, ...]             # one pair per block; the draft's P is the only one
    Q: tuple[G1Point, ...]
    S: G2Point
    # The tag: bytes the proof is bound to, hashed into the challenge with the statement, normally the
    # application's encrypted message. A proof for one value does not verify for another, so
    # whoever proved the statement also committed to these bytes. Empty when there is no tag.
    tag: bytes = b""

@dataclass(frozen=True)
class Witness:
    """(s, mu, b_1..b_l, t_1..t_l, f, g). All of it is secret to the sender and none of it is
    printed here. The id bits are also the vector of the sender's own key, which that key's
    holder may print (`SK.y`, `Membership.leaf`); what must not happen is that they appear
    beside a broadcast."""
    s: Scalar = field(repr=False)
    mu: tuple[Vec, ...] = field(repr=False)         # one pair per block
    b: tuple[Scalar, ...] = field(repr=False)
    t: tuple[Scalar, ...] = field(repr=False)
    f: Vec = field(repr=False)
    g: Vec = field(repr=False)

def blocks_of(sizes: Sequence[int]) -> tuple[range, ...]:
    """Consecutive ranges of coordinates with the given sizes."""
    blocks: list[range] = []
    for size in sizes:
        start = blocks[-1].stop if blocks else 0
        blocks.append(range(start, start + size))
    return tuple(blocks)

def committed(stmt: Statement, which: Sequence[int] | None = None) -> Vec2:
    """W_n' + P, with P the sum of every block's commitment, or of the blocks listed."""
    ks = range(len(stmt.P)) if which is None else which
    return total2([stmt.pk.W[-1], *(stmt.P[k] for k in ks)])

def _mu(w: Witness, which: Sequence[int] | None = None) -> Vec:
    ks = range(len(w.mu)) if which is None else which
    return (sum(w.mu[k][0] for k in ks), sum(w.mu[k][1] for k in ks))

def commitment(pk: MPK, b: Sequence[Scalar], block: range, mu: Vec) -> Vec2:
    """P = sum_{i in block} [b_i]W_i' + ([mu_1]A_1', [mu_2]A_1').  Each component gets its own
    mask on the base A_1', so P is uniform whatever the bits are."""
    return total2([(pk.A[0]*mu[0], pk.A[0]*mu[1]), *(scale(pk.W[i], b[i]) for i in block)])


# ---- the relations of 3.4 ----

def rel_a(pp: Params, stmt: Statement, w: Witness) -> bool:
    """(a) One s for everything:  C0 = [s]A'"""
    return stmt.ct.C0 == scale(stmt.pk.A, w.s)

def rel_b(pp: Params, stmt: Statement, w: Witness, blocks: Sequence[range]) -> bool:
    """(b) The commitments open, in both groups to the same bits"""
    return (all(P_k == commitment(stmt.pk, w.b, block, mu_k) for P_k, block, mu_k in zip(stmt.P, blocks, w.mu))
            and all(Q_i == pp.curve.G1*b_i + pp.H*t_i for Q_i, b_i, t_i in zip(stmt.Q, w.b, w.t)))

def rel_c(pp: Params, stmt: Statement, w: Witness) -> bool:
    """(c) S has a known representation that does not involve T':  S = f.A' + g.(W_n' + P)"""
    return stmt.S == dot(w.f, stmt.pk.A) + dot(w.g, committed(stmt))

def rel_d(pp: Params, stmt: Statement, w: Witness, blocks: Sequence[range], which: Sequence[int] | None = None) -> bool:
    """(d) "I am a recipient", over every block or over the blocks listed:
    sum [b_i]C_i + C_n = [s](W_n' + P) - ([mu_1]C_01, [mu_2]C_01)"""
    ks = range(len(blocks)) if which is None else which
    lhs = total2([stmt.ct.C[-1], *(scale(stmt.ct.C[i], w.b[i]) for k in ks for i in blocks[k])])
    mu = _mu(w, ks)
    C01 = stmt.ct.C0[0]
    return lhs == sub(scale(committed(stmt, ks), w.s), (C01*mu[0], C01*mu[1]))

def opens_to(pp: Params, stmt: Statement, w: Witness, i: int, bit: int) -> bool:
    """Q_i - [bit]G1 = [t_i]H"""
    return stmt.Q[i] - pp.curve.G1*bit == pp.H*w.t[i]

def pinned_0(pp: Params, stmt: Statement, w: Witness, i: int) -> bool:
    """Pinned, my bit is 0:  C_i = [s](W_i' + U')  and  Q_i = [t_i]H"""
    return stmt.ct.C[i] == scale(add(stmt.pk.W[i], stmt.pk.U), w.s) and opens_to(pp, stmt, w, i, 0)

def pinned_1(pp: Params, stmt: Statement, w: Witness, i: int) -> bool:
    """Pinned, my bit is 1:  C_i = [s](W_i' - U')  and  Q_i - G1 = [t_i]H"""
    return stmt.ct.C[i] == scale(sub(stmt.pk.W[i], stmt.pk.U), w.s) and opens_to(pp, stmt, w, i, 1)

def dont_care(pp: Params, stmt: Statement, w: Witness, i: int) -> bool:
    """Don't care:  C_i = [s]W_i'"""
    return stmt.ct.C[i] == scale(stmt.pk.W[i], w.s)

def rel_e(pp: Params, stmt: Statement, w: Witness, l: int) -> bool:
    """(e) The target is a subtree on the sender's path. For each id bit one of three branches
    holds; the third, "don't care, and so is the next id bit", is what makes it a subtree.
    The last id bit has no next id bit: the constant coordinate is fixed by (d) alone."""
    def free(i: int) -> bool:
        return i >= l or dont_care(pp, stmt, w, i)
    return all(pinned_0(pp, stmt, w, i) or pinned_1(pp, stmt, w, i) or (free(i) and free(i + 1))
               for i in range(l))


# ---- the transcript (appendix "Subtree proof transcript") ----

def common_map(pp: Params, stmt: Statement) -> list[Equation]:
    """(a)-(d) as one linear map, witnesses on the left. One response per scalar, in the order
    s, mu_1, mu_2, b_1..b_l, t_1..t_l, f_1, f_2, g_1, g_2; a vector equation contributes its
    two coordinates in order."""
    l, pk, ct = pp.l, stmt.pk, stmt.ct
    S_, MU, B, T, F, G = 0, 1, 3, 3 + l, 3 + 2*l, 5 + 2*l
    P = stmt.P[0]
    Y = committed(stmt)                                             # W_n' + P
    C01 = ct.C0[0]
    eqs: list[Equation] = []
    for j in range(2):                                              # (a) C_0 = [s]A'
        eqs.append(Equation(ct.C0[j], ((S_, pk.A[j]),)))
    for j in range(2):                                              # (b) P = sum [b_i]W_i' + ([mu_1]A_1', [mu_2]A_1')
        eqs.append(Equation(P[j], (*((B + i, pk.W[i][j]) for i in range(l)), (MU + j, pk.A[0]))))
    for i in range(l):                                              # (b) Q_i = [b_i]G1 + [t_i]H
        eqs.append(Equation(stmt.Q[i], ((B + i, pp.curve.G1), (T + i, pp.H))))
    eqs.append(Equation(stmt.S, ((F, pk.A[0]), (F + 1, pk.A[1]), (G, Y[0]), (G + 1, Y[1]))))    # (c)
    for j in range(2):                                              # (d) [s](W_n' + P) - [mu_j]C_01 - sum [b_i]C_i = C_n
        eqs.append(Equation(ct.C[l][j], ((S_, Y[j]), (MU + j, -C01), *((B + i, -ct.C[i][j]) for i in range(l)))))
    return eqs

def _common_witness(w: Witness) -> list[Scalar]:
    return [w.s, *w.mu[0], *w.b, *w.t, *w.f, *w.g]

def branch_maps(pp: Params, stmt: Statement, i: int) -> tuple[list[Equation], list[Equation], list[Equation]]:
    """The three branches of (e) at id bit i, in the order of 3.4. Each opens with the anchor
    [s_i]A_1' = C_01, which makes the branch's own scalar s_i equal to the common s without
    sharing a response across branches. The pinned branches have witnesses (s_i, t_i') and the
    unpinned one (s_i); the last unpinned branch has no next-bit equation."""
    l, pk, ct, G1, H = pp.l, stmt.pk, stmt.ct, pp.curve.G1, pp.H
    anchor = Equation(ct.C0[0], ((0, pk.A[0]),))
    pinned0 = [anchor, *(Equation(ct.C[i][j], ((0, pk.W[i][j] + pk.U[j]),)) for j in range(2)), Equation(stmt.Q[i], ((1, H),))]
    pinned1 = [anchor, *(Equation(ct.C[i][j], ((0, pk.W[i][j] - pk.U[j]),)) for j in range(2)), Equation(stmt.Q[i] - G1, ((1, H),))]
    free = [anchor, *(Equation(ct.C[i][j], ((0, pk.W[i][j]),)) for j in range(2))]
    if i + 1 < l:
        free += [Equation(ct.C[i + 1][j], ((0, pk.W[i + 1][j]),)) for j in range(2)]
    return pinned0, pinned1, free

_BRANCH_WITNESSES = (2, 2, 1)

@dataclass(frozen=True)
class BitProof:
    d1: Scalar                              # the first two branch challenges; the third is c - d1 - d2
    d2: Scalar
    z: tuple[tuple[Scalar, ...], tuple[Scalar, ...], tuple[Scalar, ...]]    # one response vector per branch

class SenderProof:
    """What travels as pi: a `Proof`, or for a policy without a transcript an `Opened` witness."""

@dataclass(frozen=True)
class Proof(SenderProof):
    """pi for the subtree policy: the root challenge, the 2l + 7 common responses, and per id
    bit two branch challenges and five responses. 9l + 8 field elements."""
    c: Scalar
    common: tuple[Scalar, ...]
    bits: tuple[BitProof, ...]

    def field_elements(self) -> int:
        return 1 + len(self.common) + sum(2 + sum(len(z) for z in bit.z) for bit in self.bits)

Challenge = Callable[[Params, Statement, Sequence[Point]], Scalar]

def statement_points(stmt: Statement) -> list[Point]:
    """The statement as the ordered list of points the proof hash covers."""
    return [*stmt.pk.vector(), *stmt.ct.C0, *(C_ij for C_i in stmt.ct.C for C_ij in C_i), *stmt.K0, *stmt.K1,
            *(P_kj for P_k in stmt.P for P_kj in P_k), *stmt.Q, stmt.S]

def challenge(pp: Params, stmt: Statement, commitments: Sequence[Point]) -> FieldElement:
    """The root challenge c: a hash to the WHOLE scalar field, zero included, of the suite's
    proof label, the entire statement, the tag, and every first message, common
    map first, then bit and branch order. The dimensions are fixed by the suite, which names l."""
    return pp.curve.hash_to_scalar(pp.label(b"proof"), *statement_points(stmt), stmt.tag, *commitments, nonzero=False)

def _commitments(pp: Params, stmt: Statement, pi: Proof) -> list[Point]:
    """Every first message, rebuilt from the responses and challenges as F(z) - [d]Y."""
    out = reconstruct(common_map(pp, stmt), pi.common, pi.c)
    for i, bit in enumerate(pi.bits):
        maps = branch_maps(pp, stmt, i)
        for j, d in enumerate((bit.d1, bit.d2, pi.c - bit.d1 - bit.d2)):
            out += reconstruct(maps[j], bit.z[j], d)
    return out

def prove(pp: Params, stmt: Statement, witness: Witness, *, hash: Challenge = challenge, strict: bool = True) -> Proof:
    """Prove(stmt, witness) -> pi

    With `strict`, refuses a witness that does not satisfy (a)-(e). Without it, produces a
    proof regardless, which will not verify unless the statement happens to be true: that is
    what a dishonest sender can do, and what the tests of rejected broadcasts need."""
    rnd = pp.curve.random_scalar
    assert len(stmt.P) == 1 and len(stmt.Q) == pp.l and len(witness.mu) == 1
    wc = _common_witness(witness)
    common = common_map(pp, stmt)
    if strict and not holds(common, wc):
        raise ValueError("the witness does not satisfy (a)-(d)")
    kc = [rnd('k') for _ in wc]                                                     # 1. masks, first messages
    commitments = first_messages(common, kc)
    plans = []
    for i in range(pp.l):
        maps = branch_maps(pp, stmt, i)
        local: tuple[list[Scalar], ...] = ([witness.s, witness.t[i]], [witness.s, witness.t[i]], [witness.s])
        true = [j for j in range(3) if holds(maps[j], local[j])]
        if strict and len(true) != 1:
            raise ValueError(f"id bit {i + 1}: {len(true)} branches of (e) hold")
        real = true[0] if true else 2
        d: list[Scalar] = [0, 0, 0]
        z: list[list[Scalar]] = [[], [], []]
        k = [rnd('k') for _ in range(_BRANCH_WITNESSES[real])]
        for j in range(3):
            if j == real:
                commitments += first_messages(maps[j], k)
            else:                                                                   # the other two: simulated
                d[j] = rnd('d')
                simulated: list[Scalar] = [rnd('z') for _ in range(_BRANCH_WITNESSES[j])]
                z[j] = simulated
                commitments += reconstruct(maps[j], simulated, d[j])
        plans.append((real, d, z, k, local[real]))
    c = hash(pp, stmt, commitments)                                                 # 2. the root challenge
    bits = []
    for real, d, z, k, w_local in plans:
        d[real] = c - sum(d[j] for j in range(3) if j != real)                      #    branch challenges sum to c
        responses: list[Scalar] = [k_i + d[real]*w_i for k_i, w_i in zip(k, w_local)]
        z[real] = responses
        bits.append(BitProof(d1=d[0], d2=d[1], z=(tuple(z[0]), tuple(z[1]), tuple(z[2]))))
    return Proof(c=c, common=tuple(k_i + c*w_i for k_i, w_i in zip(kc, wc)), bits=tuple(bits))     # 3. transmit

def verify(pp: Params, stmt: Statement, pi: SenderProof, *, hash: Challenge = challenge) -> bool:
    """Verify(stmt, pi) -> ok or bottom. Rebuilds every first message and accepts iff hashing
    them gives back the root challenge. (V0) and (V2) are the containing protocol's."""
    if not isinstance(pi, Proof) or len(stmt.P) != 1 or len(stmt.Q) != pp.l:
        return False
    if len(pi.bits) != pp.l or len(pi.common) != 2*pp.l + 7:
        return False
    if any(tuple(len(z) for z in bit.z) != _BRANCH_WITNESSES for bit in pi.bits):
        return False
    return pp.curve.is_zero(hash(pp, stmt, _commitments(pp, stmt, pi)) - pi.c)

def simulate(pp: Params, stmt: Statement) -> tuple[Proof, list[Point]]:
    """A proof made with no witness: choose the root challenge, two challenges per bit and
    every response, and rebuild the first messages. It verifies under a proof hash programmed
    to return pi.c at (stmt, the returned first messages), and under no other."""
    rnd = pp.curve.random_scalar
    bits = tuple(BitProof(d1=rnd('d'), d2=rnd('d'),
                          z=(tuple(rnd('z') for _ in range(2)), tuple(rnd('z') for _ in range(2)), (rnd('z'),)))
                 for _ in range(pp.l))
    pi = Proof(c=rnd('c'), common=tuple(rnd('z') for _ in range(2*pp.l + 7)), bits=bits)
    return pi, _commitments(pp, stmt, pi)


# ---- proof systems ----

@dataclass(frozen=True)
class ProofSystem:
    """What Broadcast and Check are parameterised by: how a sender proves and a verifier checks."""
    name: str
    prove: Callable[[Params, Statement, Witness], SenderProof]
    verify: Callable[[Params, Statement, SenderProof], bool]

def subtree_relations(pp: Params, stmt: Statement, w: Witness) -> bool:
    """(a)-(e) for the subtree policy, as a predicate on a witness in the clear."""
    blocks = blocks_of([pp.l])
    return (len(stmt.P) == 1 and len(stmt.Q) == pp.l
            and rel_a(pp, stmt, w)
            and rel_b(pp, stmt, w, blocks)
            and rel_c(pp, stmt, w)
            and rel_d(pp, stmt, w, blocks)
            and rel_e(pp, stmt, w, pp.l))

# The scheme's proof system. Proving is not strict here because `broadcast_vector` exists to
# try vectors the paper never sends; an honest Broadcast only ever proves true statements.
SUBTREE = ProofSystem(name="subtree", prove=lambda pp, stmt, w: prove(pp, stmt, w, strict=False), verify=verify)

@dataclass(frozen=True)
class Opened(SenderProof):
    """NOT a proof: the witness, in the clear, with the bytes it was made for."""
    witness: Witness
    tag: bytes = b""

def opened(name: str, relations: Callable[[Params, Statement, Witness], bool]) -> ProofSystem:
    """A stand-in proof system for a policy whose transcript is not written: the "proof" is the
    witness and the verifier evaluates the policy's relations on it. It hides nothing and is for
    modelling what a verifier accepts."""
    def check(pp: Params, stmt: Statement, pi: SenderProof) -> bool:
        return isinstance(pi, Opened) and pi.tag == stmt.tag and relations(pp, stmt, pi.witness)
    return ProofSystem(name=name, prove=lambda pp, stmt, w: Opened(witness=w, tag=stmt.tag), verify=check)

SUBTREE_OPENED = opened("subtree, witness in the clear", subtree_relations)
