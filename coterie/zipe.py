#!/usr/bin/python3
# Second base layer: the weakly attribute-hiding zero-inner-product scheme of ePrint 2015/409
# (Chen, Gay, Wee, appendix C) for k = 1, i.e. under SXDH. See reference/NOTE-2015-409.md.
#
# Two changes from the paper, both mine:
#   1. G1 and G2 are swapped, so keys are in G1 (the issuer only works in G1) and the public
#      key and ciphertext are in G2, as in c3.
#   2. The public key carries T = [k^T a]G2 where the paper has the GT element
#      e(G1, G2)^(k^T a). The paper's element is e(G1, T). T is needed so that the
#      arbitrator's certificate, which signs G2 vectors, covers it. Checked against the
#      paper's proof lemma by lemma (DRAFTv2.md 4.3); not a written proof.
#
# Notation is DRAFTv2.md's: lowercase for scalars, uppercase for points, [x]P for a scalar
# multiple, G1 and G2 the generators. Additive, so the paper's products are sums here.
#
#   secrets:  a, v, k in Zq^2,  u, omega_1..omega_n in Zq^(2x2)
#   mpk:      A = [a]G2,  U = [u^T a]G2,  W_i = [omega_i^T a]G2,  T = [k^T a]G2
#   ct for x: C0 = [s]A,  C_i = [s]([x_i]U + W_i),   K = e(G1, T)^s
#   key for y, fresh r:  K0 = [v r]G1,  K1 = [k + (sum y_i omega_i) v r]G1
#   decrypt:  C_y = sum [y_i]C_i,  K' = e(K1, C0) * e(K0, -C_y)
# Decryption gives K * e(G1, G2)^(-s r <x,y> a^T u v), so with s, r and a^T u v non-zero the
# holder of a key for y gets K iff <x, y> = 0. The draft's Setup and KeyGen resample on
# a^T u v = 0, on an identity in mpk and on r = 0; symbols here never take those values.
#
# Names in this file against the draft's:
#   draft   a   v      k       omega_i   A      U       W_i       T
#   here    A   msk.B  msk.kk  msk.W[i]  mpk.A  mpk.UA  mpk.WA[i] mpk.tau
# (a and u exist only inside zipe_setup, as the locals A and U.)
from dataclasses import dataclass
from typing import Optional, Sequence
from sympy import Matrix
from .type3 import G1, G2, pairing, G1Element, G2Element, GTElement
from .common import Scalar, secret, gt_prod

Vec1 = list[G1Element]      # an element of G1^2
Vec2 = list[G2Element]      # an element of G2^2

def vec1(m: Sequence[Scalar]) -> Vec1: return [G1(m[0]), G1(m[1])]
def vec2(m: Sequence[Scalar]) -> Vec2: return [G2(m[0]), G2(m[1])]
def pair_vec(a: Vec1, b: Vec2) -> GTElement: return gt_prod(pairing(a_i, b_i) for a_i, b_i in zip(a, b))
def scale1(v: Vec1, k: Scalar) -> Vec1: return [v_i*k for v_i in v]
def scale2(v: Vec2, k: Scalar) -> Vec2: return [v_i*k for v_i in v]
def add1(u: Vec1, v: Vec1) -> Vec1: return [a + b for a, b in zip(u, v)]
def add2(u: Vec2, v: Vec2) -> Vec2: return [a + b for a, b in zip(u, v)]
def sub2(u: Vec2, v: Vec2) -> Vec2: return [a - b for a, b in zip(u, v)]
def dot2(d: Sequence[Scalar], v: Vec2) -> G2Element: return v[0]*d[0] + v[1]*d[1]

@dataclass
class ZIPE_MSK:
    kk: Scalar          # k in the draft, a 2-vector
    B: Scalar           # v in the draft, a 2-vector
    W: list[Scalar]     # omega_1..omega_n in the draft, 2x2 matrices

@dataclass
class ZIPE_MPK:
    A: Vec2             # A   = [a]G2
    UA: Vec2            # U   = [u^T a]G2
    WA: list[Vec2]      # W_i = [omega_i^T a]G2
    tau: G2Element      # T   = [k^T a]G2

@dataclass
class ZIPE_SK:
    y: list[Scalar]
    K0: Vec1            # [v r]G1
    K1: Vec1            # [k + (sum y_i omega_i) v r]G1

@dataclass
class ZIPE_Ciphertext:
    C0: Vec2
    C: list[Vec2]

def _rand_vec() -> Scalar: return Matrix([secret('m'), secret('m')])
def _rand_mat() -> Scalar: return Matrix(2, 2, [secret('m') for _ in range(4)])

def zipe_setup(n: int) -> tuple[ZIPE_MSK, ZIPE_MPK]:
    A, B, kk, U = _rand_vec(), _rand_vec(), _rand_vec(), _rand_mat()
    W = [_rand_mat() for _ in range(n)]
    mpk = ZIPE_MPK(A=vec2(A), UA=vec2(U.T*A), WA=[vec2(W_i.T*A) for W_i in W], tau=G2((kk.T*A)[0]))
    return ZIPE_MSK(kk=kk, B=B, W=W), mpk

# Issuer: field arithmetic, then four exponentiations in G1 whatever n is
def zipe_keygen(msk: ZIPE_MSK, y: Sequence[Scalar], r: Optional[Scalar] = None) -> ZIPE_SK:
    assert len(y) == len(msk.W)
    if r is None:
        r = secret('r')
    Br = msk.B*r
    yW = msk.W[0]*y[0]
    for W_i, y_i in zip(msk.W[1:], y[1:]):
        yW = yW + W_i*y_i
    return ZIPE_SK(y=list(y), K0=vec1(Br), K1=vec1(msk.kk + yW*Br))

def zipe_point(mpk: ZIPE_MPK, s: Scalar) -> GTElement:
    return pairing(G1(1), mpk.tau) ** s

def zipe_encrypt(mpk: ZIPE_MPK, x: Sequence[Scalar], s: Optional[Scalar] = None) -> tuple[ZIPE_Ciphertext, GTElement]:
    assert len(x) == len(mpk.WA)
    if s is None:
        s = secret('s')
    C = [add2(scale2(mpk.UA, x_i*s), scale2(WA_i, s)) for x_i, WA_i in zip(x, mpk.WA)]
    return ZIPE_Ciphertext(C0=scale2(mpk.A, s), C=C), zipe_point(mpk, s)

# Receiver: four pairings, plus a sum over the ciphertext
def zipe_decrypt(sk: ZIPE_SK, ct: ZIPE_Ciphertext) -> GTElement:
    acc = scale2(ct.C[0], -sk.y[0])
    for C_i, y_i in zip(ct.C[1:], sk.y[1:]):
        acc = add2(acc, scale2(C_i, -y_i))
    return pair_vec(sk.K1, ct.C0) * pair_vec(sk.K0, acc)

def weighted_WA(mpk: ZIPE_MPK, y: Sequence[Scalar]) -> Vec2:
    acc = scale2(mpk.WA[0], y[0])
    for WA_i, y_i in zip(mpk.WA[1:], y[1:]):
        acc = add2(acc, scale2(WA_i, y_i))
    return acc

# A key can be checked against the public key, (KeyEq) in the draft:
#   e(K1, A) == e(G1, T) * e(K0, W_y),   W_y = sum [y_i]W_i
# and e(K0, U) is not the identity. That pairing is e(G1, G2)^(r a^T u v), and decryption
# gives K * e(G1, G2)^(-s r <x,y> a^T u v): with r = 0 or a^T u v = 0 a key would decrypt
# every target. Symbolic keys never hit either case; review/feedback_checks.py forces them.
def zipe_key_verify(mpk: ZIPE_MPK, sk: ZIPE_SK) -> bool:
    if len(sk.y) != len(mpk.WA):
        return False
    if pair_vec(sk.K0, mpk.UA).is_identity():
        return False
    return pair_vec(sk.K1, mpk.A) == pairing(G1(1), mpk.tau) * pair_vec(sk.K0, weighted_WA(mpk, sk.y))

# Opaque issuer, as in rerand.py: the sender shows rho*mpk. Ciphertexts under it decrypt with
# the original keys, to a point the sender knows, and keys still verify against it.
def zipe_mpk_rerand(mpk: ZIPE_MPK, rho: Scalar) -> ZIPE_MPK:
    return ZIPE_MPK(A=scale2(mpk.A, rho), UA=scale2(mpk.UA, rho),
                    WA=[scale2(WA_i, rho) for WA_i in mpk.WA], tau=mpk.tau*rho)

# The vector the arbitrator certifies: 2n + 5 elements of G2
def zipe_mpk_vector(mpk: ZIPE_MPK) -> list[G2Element]:
    return mpk.A + mpk.UA + [e for WA_i in mpk.WA for e in WA_i] + [mpk.tau]

def zipe_mpk_from_vector(M: list[G2Element]) -> ZIPE_MPK:
    n = (len(M) - 5) // 2
    return ZIPE_MPK(A=M[0:2], UA=M[2:4], WA=[M[4 + 2*i:6 + 2*i] for i in range(n)], tau=M[-1])
