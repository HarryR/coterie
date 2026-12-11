# paper/README.md sections 2.1 and 2.2: the base layer.
#
# The weakly attribute-hiding zero-inner-product scheme of ePrint 2015/409 (Chen, Gay, Wee,
# appendix C) under SXDH, with two changes: G1 and G2 are swapped so that keys are in G1, and
# the public key carries T = [k^T a]G2 where the paper has the GT element e(G1, T).
#
# That the paper's reductions carry over under those two changes is argued in the write-up's
# appendix (weak attribute hiding with T public, one challenge, adaptive key queries), which
# also supplies the step the paper states without proof (its Lemma 2). That argument has had
# one independent check (proofs/checks/base_scheme_transfer.py) and no external review. Everything built
# on the base scheme is conditional on it.
#
# Names and numbered steps are the draft's: lowercase for scalars, uppercase for points.
#   secrets:  a, v, k in Zq^2,  u, omega_1..omega_n in Zq^(2x2)
#   mpk:      A = [a]G2,  U = [u^T a]G2,  W_i = [omega_i^T a]G2,  T = [k^T a]G2
#   key for y:  K0 = [v r]G1,  K1 = [k + (sum y_i omega_i) v r]G1
#   ct for x:   C0 = [s]A,  C_i = [s]([x_i]U + W_i),   K = e(G1, T)^s
from __future__ import annotations
import functools
import operator
from dataclasses import dataclass, field
from typing import Iterable, Sequence, TypeVar
from .curve import G1Point, G2Point, GTPoint, Point, Scalar
from .params import Params

P = TypeVar('P', bound=Point)

Vec1 = tuple[G1Point, G1Point]          # an element of G1^2
Vec2 = tuple[G2Point, G2Point]          # an element of G2^2
Vec = tuple[Scalar, Scalar]             # an element of Zq^2
Mat = tuple[Vec, Vec]                   # an element of Zq^(2x2), as two rows


# ---- pairs of points ----

def add(L: tuple[P, P], R: tuple[P, P]) -> tuple[P, P]:
    return (L[0] + R[0], L[1] + R[1])

def sub(L: tuple[P, P], R: tuple[P, P]) -> tuple[P, P]:
    return (L[0] - R[0], L[1] - R[1])

def neg(R: tuple[P, P]) -> tuple[P, P]:
    return (-R[0], -R[1])

def scale(R: tuple[P, P], r: Scalar) -> tuple[P, P]:
    """[r]R, componentwise"""
    return (R[0]*r, R[1]*r)

def total(points: Iterable[P]) -> P:
    """The sum of a non-empty sequence of points."""
    return functools.reduce(operator.add, points)

def total2(pairs: Iterable[tuple[P, P]]) -> tuple[P, P]:
    """The sum of a non-empty sequence of pairs."""
    return functools.reduce(add, pairs)

def lift(R: P, r: Vec) -> tuple[P, P]:
    """[r]R for a pair of scalars r: ([r_1]R, [r_2]R)"""
    return (R*r[0], R*r[1])

def dot(r: Vec, R: tuple[P, P]) -> P:
    """r . R = [r_1]R_1 + [r_2]R_2"""
    return R[0]*r[0] + R[1]*r[1]

def pairs(L: Vec1, R: Vec2) -> list[tuple[G1Point, G2Point]]:
    """The two terms of e(L, R) = e(L_1, R_1) * e(L_2, R_2), for a pairing product."""
    return [(L[0], R[0]), (L[1], R[1])]

def e(pp: Params, L: Vec1, R: Vec2) -> GTPoint:
    """e(L, R) = e(L_1, R_1) * e(L_2, R_2)"""
    return pp.curve.pairing_product(pairs(L, R))

def product(terms: Iterable[GTPoint]) -> GTPoint:
    return functools.reduce(operator.mul, terms)


# ---- pairs and 2x2 matrices of scalars ----

def inner(x: Sequence[Scalar], y: Sequence[Scalar]) -> Scalar:
    """<x, y>"""
    return sum(x_i*y_i for x_i, y_i in zip(x, y))

def _vec(pp: Params, hint: str) -> Vec:
    return (pp.curve.random_scalar(hint), pp.curve.random_scalar(hint))

def _mat(pp: Params, hint: str) -> Mat:
    return (_vec(pp, hint), _vec(pp, hint))

def _mat_vec(m: Mat, v: Vec) -> Vec:
    """m v"""
    return (m[0][0]*v[0] + m[0][1]*v[1], m[1][0]*v[0] + m[1][1]*v[1])

def _mat_T_vec(m: Mat, v: Vec) -> Vec:
    """m^T v"""
    return (m[0][0]*v[0] + m[1][0]*v[1], m[0][1]*v[0] + m[1][1]*v[1])


# ---- keys and ciphertexts ----

@dataclass(frozen=True)
class MSK:
    # secret: none of it is printed
    k: Vec = field(repr=False)
    v: Vec = field(repr=False)
    omega: tuple[Mat, ...] = field(repr=False)      # omega_1, ..., omega_n

@dataclass(frozen=True)
class MPK:
    A: Vec2                             # [a]G2
    U: Vec2                             # [u^T a]G2
    W: tuple[Vec2, ...]                 # W_i = [omega_i^T a]G2, for i = 1..n
    T: G2Point                          # [k^T a]G2

    @property
    def n(self) -> int:
        return len(self.W)

    def vector(self) -> tuple[G2Point, ...]:
        """The 2n + 5 elements of G2 in the order A_1, A_2, U_1, U_2, W_11, W_12, ..., W_n1, W_n2, T.
        This is what the arbitrator certifies (3.1)."""
        return (*self.A, *self.U, *(W_ij for W_i in self.W for W_ij in W_i), self.T)

    @staticmethod
    def from_vector(M: Sequence[G2Point]) -> MPK:
        n = (len(M) - 5) // 2
        return MPK(A=(M[0], M[1]), U=(M[2], M[3]), W=tuple((M[4 + 2*i], M[5 + 2*i]) for i in range(n)), T=M[-1])

    def scaled(self, rho: Scalar, A1: G2Point | None = None) -> MPK:
        """[rho]mpk. Keys still verify against it, and a ciphertext under it with randomness s
        is a ciphertext under mpk with randomness rho*s. `A1` is [rho]A_1 if the caller has
        already computed it, as Receive has for its filter."""
        A = (self.A[0]*rho if A1 is None else A1, self.A[1]*rho)
        return MPK(A=A, U=scale(self.U, rho), W=tuple(scale(W_i, rho) for W_i in self.W), T=self.T*rho)

@dataclass(frozen=True)
class SK:
    y: tuple[Scalar, ...]
    K0: Vec1 = field(repr=False)        # [v r]G1                               secret: not printed
    K1: Vec1 = field(repr=False)        # [k + (sum y_i omega_i) v r]G1         secret: not printed

@dataclass(frozen=True)
class Ciphertext:
    C0: Vec2
    C: tuple[Vec2, ...]                 # C_1, ..., C_n


# ---- 2.1 ----

def setup(pp: Params, n: int) -> tuple[MPK, MSK]:
    """Setup(n) -> (mpk, msk)"""
    cv = pp.curve
    while True:
        a, v, k = _vec(pp, 'a'), _vec(pp, 'v'), _vec(pp, 'k')                       # 1
        u = _mat(pp, 'u')                                                           # 2
        omega = tuple(_mat(pp, 'w') for _ in range(n))
        if cv.is_zero(inner(a, _mat_vec(u, v))):                                    # 3
            continue
        A = lift(cv.G2, a)                                                          # 4
        U = lift(cv.G2, _mat_T_vec(u, a))                                           # 5
        W = tuple(lift(cv.G2, _mat_T_vec(omega_i, a)) for omega_i in omega)         # 6
        T = cv.G2*inner(k, a)                                                       # 7
        mpk = MPK(A=A, U=U, W=W, T=T)                                               # 8
        if any(M_i.is_identity() for M_i in mpk.vector()):                          # 9
            continue
        msk = MSK(k=k, v=v, omega=omega)                                            # 10
        return mpk, msk

def keygen(pp: Params, msk: MSK, y: Sequence[Scalar], *, r: Scalar | None = None) -> SK:
    """KeyGen(msk, y) -> sk.  Four exponentiations in G1 whatever n is. r is fresh for every
    key and non-zero; tests pass it explicitly to see what happens otherwise."""
    cv = pp.curve
    assert len(y) == len(msk.omega)
    if r is None:
        r = cv.random_scalar('r', nonzero=True)                                     # 1
    vr: Vec = (msk.v[0]*r, msk.v[1]*r)
    K0 = lift(cv.G1, vr)                                                            # 2
    y_omega_vr = [_mat_vec(omega_i, vr) for omega_i in msk.omega]
    K1 = lift(cv.G1, (msk.k[0] + sum(y_i*t[0] for y_i, t in zip(y, y_omega_vr)),    # 3
                      msk.k[1] + sum(y_i*t[1] for y_i, t in zip(y, y_omega_vr))))
    return SK(y=tuple(y), K0=K0, K1=K1)                                             # 4

def derived_point(pp: Params, mpk: MPK, s: Scalar) -> GTPoint:
    """K = e(G1, T)^s"""
    return pp.curve.pairing(pp.curve.G1, mpk.T)**s

def ciphertext(mpk: MPK, x: Sequence[Scalar], s: Scalar) -> Ciphertext:
    """Steps 1 to 3 of Enc, without the derived point."""
    assert len(x) == mpk.n
    C0 = scale(mpk.A, s)                                                            # 1
    C = tuple(scale(add(scale(mpk.U, x_i), W_i), s) for x_i, W_i in zip(x, mpk.W))  # 2
    return Ciphertext(C0=C0, C=C)                                                   # 3

def enc(pp: Params, mpk: MPK, x: Sequence[Scalar], *, s: Scalar | None = None) -> tuple[Ciphertext, GTPoint]:
    """Enc(mpk, x; s) -> (ct, K)"""
    if s is None:
        s = pp.curve.random_scalar('s', nonzero=True)
    ct = ciphertext(mpk, x, s)
    K = derived_point(pp, mpk, s)                                                   # 4
    return ct, K

def ciphertext_sum(ct: Ciphertext, y: Sequence[Scalar]) -> Vec2:
    """Step 1 of Dec: C_y = sum_i [y_i]C_i. It depends on the key only through its vector, so
    keys for the same id under different issuers share it."""
    assert len(y) == len(ct.C)
    return total2(scale(C_i, y_i) for C_i, y_i in zip(ct.C, y))

def dec(pp: Params, sk: SK, ct: Ciphertext, *, C_y: Vec2 | None = None) -> GTPoint:
    """Dec(sk, ct) -> K^.  Always outputs a point and never rejects:
    K^ = K * e(G1, G2)^(-s r <x, y> a^T u v), so K^ = K iff <x, y> = 0.
    `C_y` is step 1 if the caller already has it."""
    if C_y is None:
        C_y = ciphertext_sum(ct, sk.y)                                              # 1
    return pp.curve.pairing_product(pairs(sk.K1, ct.C0) + pairs(sk.K0, neg(C_y)))  # 2: one product of four terms


# ---- 2.2 ----

def key_verify(pp: Params, mpk: MPK, sk: SK) -> bool:
    """KeyVerify(mpk, sk) -> ok or bottom"""
    cv = pp.curve
    if len(sk.y) != mpk.n:                                                          # 1
        return False
    if cv.pairing_check(pairs(sk.K0, mpk.U)):                                       # 2
        return False                    # e(K0, U) = e(G1, G2)^(r a^T u v): r = 0 or a^T u v = 0
    W_y = total2(scale(W_i, y_i) for W_i, y_i in zip(mpk.W, sk.y))                  # 3
    return cv.pairing_check(pairs(sk.K1, mpk.A) + [(-cv.G1, mpk.T)] + pairs(neg(sk.K0), W_y))   # 4 (KeyEq)
