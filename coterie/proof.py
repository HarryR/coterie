# paper/DRAFTv2.md sections 2.6 and 3.4: the sender's proof.
#
# NO PROOF PROTOCOL IS WRITTEN. `prove` returns the witness itself and `verify` evaluates the
# relations (a)-(e) on it, so a "proof" here hides nothing. The boundary is the real one,
# Prove(stmt, witness) -> pi and Verify(stmt, pi): a Fiat-Shamir protocol later replaces
# these two functions and nothing else.
#
# The bits of the key are committed twice. In G2, as one sum P per block of coordinates,
# because (V2) and "I am a recipient" only ever use the sum. In G1, bit by bit as Q_i, because
# the per-bit statements need something to open. The draft has one block; the functions take
# the blocks explicitly so that policies with several can reuse them (experiments/dual.py).
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from .curve import G1Point, G2Point, Scalar
from .params import Params
from .zipe import MPK, Ciphertext, Vec, Vec1, Vec2, add, dot, scale, sub, total2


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

@dataclass(frozen=True)
class Witness:
    """(s, mu, b_1..b_l, t_1..t_l, f, g)"""
    s: Scalar
    mu: tuple[Vec, ...]             # one pair per block
    b: tuple[Scalar, ...]
    t: tuple[Scalar, ...]
    f: Vec
    g: Vec

@dataclass(frozen=True)
class Proof:
    """The stand-in for pi: the witness, in the clear."""
    witness: Witness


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


# ---- 2.6 ----

def prove(pp: Params, stmt: Statement, witness: Witness) -> Proof:
    """Prove(stmt, witness) -> pi"""
    return Proof(witness=witness)

def verify(pp: Params, stmt: Statement, pi: Proof) -> bool:
    """Verify(stmt, pi) -> ok or bottom, for (a)-(e) of the subtree policy"""
    w = pi.witness
    blocks = blocks_of([pp.l])
    return (len(stmt.P) == 1 and len(stmt.Q) == pp.l
            and rel_a(pp, stmt, w)
            and rel_b(pp, stmt, w, blocks)
            and rel_c(pp, stmt, w)
            and rel_d(pp, stmt, w, blocks)
            and rel_e(pp, stmt, w, pp.l))
