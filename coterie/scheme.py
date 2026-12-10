# paper/DRAFTv2.md section 3: the construction.
#
# One function per algorithm of the draft, with its name, argument order and numbered steps.
# Every function takes the public parameters pp first. "ok or bottom" is a bool, and
# "key or bottom" is the key or None. For each check there is also a `_failure` variant
# that names the first step that rejected, which is what the tests assert on.
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from . import sig, zipe
from .curve import G1Point, G2Point, Scalar
from .params import Params
from .policy import Id, encode, id_bits, key_vector
from .proof import Proof, Statement, Witness, blocks_of, commitment, committed, prove, verify
from .hashes import h_rho, kdf
from .zipe import MPK, MSK, SK, Ciphertext, Vec, Vec1, Vec2, add, dot, e, lift


@dataclass(frozen=True)
class Broadcast:
    """beta = (mpk', sigma', ct, K0', K1', P, Q_1..Q_l, S, pi). The primes are dropped in the
    field names: everything in a broadcast is the sender's re-randomised or blinded version."""
    mpk: MPK                        # [rho]mpk. For the arbitrator; a member reads only A_1' from it
    sigma: sig.Signature            # the adapted certificate. For the arbitrator only
    ct: Ciphertext
    K0: Vec1
    K1: Vec1
    P: tuple[Vec2, ...]             # one pair per block; the draft has one block
    Q: tuple[G1Point, ...]
    S: G2Point
    pi: Proof


# ---- 3.1 Setup, certification, issuance ----

def arb_setup(pp: Params) -> tuple[sig.SigningKey, sig.VerifyKey]:
    """ArbSetup(l) -> (ask, apk)"""
    return sig.keygen(pp, 2*pp.n + 5)                                           # 1

def issuer_setup(pp: Params) -> tuple[MPK, MSK]:
    """IssuerSetup(l) -> (mpk, msk)"""
    return zipe.setup(pp, pp.n)                                                 # 1

def certify(pp: Params, ask: sig.SigningKey, mpk: MPK) -> sig.Signature:
    """Certify(ask, mpk) -> sigma"""
    return sig.sign(pp, ask, mpk.vector())                                      # 1

def issue(pp: Params, msk: MSK, b: Id) -> SK:
    """Issue(msk, b) -> sk, for an id b in {0,1}^l.

    The issuer builds the key vector from the id itself and never accepts a vector from a
    member: every key coordinate is a bit and the last is 1. The counting lemma (4.1) depends
    on that, and nobody but the issuer can enforce it for other members' keys."""
    if len(b) != pp.l or any(b_i not in (0, 1) for b_i in b):
        raise ValueError("an id is l bits")
    y = key_vector(b)                                                           # 1
    return zipe.keygen(pp, msk, y)                                              # 2

def accept_key(pp: Params, mpk: MPK, sk: SK, b: Id) -> bool:
    """AcceptKey(mpk, sk, b) -> ok or bottom, run by the member on receipt, for their own id b"""
    if tuple(sk.y) != key_vector(b):                                            # 1
        return False
    return zipe.key_verify(pp, mpk, sk)                                         # 2


# ---- 3.3 Broadcast ----

def broadcast(pp: Params, mpk: MPK, sigma: sig.Signature, sk: SK, j: int) -> tuple[Broadcast, bytes]:
    """Broadcast(mpk, sigma, sk, j) -> (beta, key), for the sender's issuer's mpk and its
    certificate sigma, the sender's key sk, and a depth j. A key encapsulation: beta goes to
    the arbitrator, and key is what the members of the addressed subtree will derive."""
    b = id_bits(sk.y)                                                           # 1. Encode
    x = encode(b, j)
    return broadcast_vector(pp, mpk, sigma, sk, x)

def broadcast_vector(pp: Params, mpk: MPK, sigma: sig.Signature, sk: SK, x: Sequence[Scalar], *,
                     sizes: Sequence[int] | None = None, z: Scalar | None = None) -> tuple[Broadcast, bytes]:
    """Steps 2 to 7 of Broadcast, for a ciphertext vector x that is already encoded.

    The draft only ever encodes a subtree on the sender's path. Taking x directly lets tests
    and other policies try anything else. `sizes` splits the committed coordinates into
    blocks, one commitment P per block (the draft has one block). `z` fixes the randomness."""
    cv = pp.curve
    y = sk.y
    b = tuple(y[:-1])
    blocks = blocks_of([len(b)] if sizes is None else sizes)
    assert blocks[-1].stop == len(b) and len(x) == mpk.n == len(y)

    # 2. Derive
    if z is None:
        z = cv.random_scalar('z', nonzero=True)
    K = zipe.derived_point(pp, mpk, z)
    rho = h_rho(pp, K)

    # 3. Re-randomise the issuer
    M_, sigma_ = sig.adapt(pp, mpk.vector(), sigma, rho)
    mpk_ = MPK.from_vector(M_)

    # 4. Encrypt
    s = z/rho
    ct = zipe.ciphertext(mpk_, x, s)

    # 5. Blind the key
    d0: Vec = (cv.random_scalar('d'), cv.random_scalar('d'))
    d1: Vec = (cv.random_scalar('d'), cv.random_scalar('d'))
    mus: tuple[Vec, ...] = tuple((cv.random_scalar('mu'), cv.random_scalar('mu')) for _ in blocks)
    t = tuple(cv.random_scalar('t') for _ in b)
    K0_ = add(sk.K0, lift(cv.G1, d0))
    P = tuple(commitment(mpk_, b, block, mu_k) for block, mu_k in zip(blocks, mus))
    Q = tuple(cv.G1*b_i + pp.H*t_i for b_i, t_i in zip(b, t))
    mu: Vec = (sum(mu_k[0] for mu_k in mus), sum(mu_k[1] for mu_k in mus))
    K1_ = add(add(sk.K1, lift(cv.G1, d1)), (K0_[0]*mu[0] + K0_[1]*mu[1], cv.G1*0))
    S = dot(d1, mpk_.A) - zipe.total(dot(d0, W_i)*y_i for y_i, W_i in zip(y, mpk_.W))
    f: Vec = (d1[0] + d0[0]*mu[0] + d0[1]*mu[1], d1[1])
    g: Vec = (-d0[0], -d0[1])

    # 6. Prove
    stmt = Statement(pk=mpk_, ct=ct, K0=K0_, K1=K1_, P=P, Q=Q, S=S)
    pi = prove(pp, stmt, Witness(s=s, mu=mus, b=b, t=t, f=f, g=g))

    # 7. Output
    beta = Broadcast(mpk=mpk_, sigma=sigma_, ct=ct, K0=K0_, K1=K1_, P=P, Q=Q, S=S, pi=pi)
    return beta, kdf(pp, K)

def statement(pk: MPK, beta: Broadcast) -> Statement:
    """stmt for a broadcast, against the public key pk"""
    return Statement(pk=pk, ct=beta.ct, K0=beta.K0, K1=beta.K1, P=beta.P, Q=beta.Q, S=beta.S)


# ---- 3.4 Checking a broadcast ----

def v2(pp: Params, stmt: Statement) -> bool:
    """(V2)  e(K1', A') = e(G1, T' + S) * e(K0', W_n' + P)

    With (b) and (c) this is the key equation for the committed vector. On its own anyone can
    satisfy it: choose K0' and K1' and solve for S, which then contains -T'."""
    cv, pk = pp.curve, stmt.pk
    return e(pp, stmt.K1, pk.A) == cv.pairing(cv.G1, pk.T + stmt.S) * e(pp, stmt.K0, committed(stmt))

def check_failure(pp: Params, pk: MPK, beta: Broadcast) -> str | None:
    """The first step of Check that rejects: "V0", "V2", "V3", or None if it accepts."""
    if beta.ct.C0[0].is_identity():                                             # 1 (V0)
        return "V0"
    stmt = statement(pk, beta)                                                  # 3
    if not v2(pp, stmt):                                                        # 2 (V2)
        return "V2"
    if not verify(pp, stmt, beta.pi):                                           # 4 (V3)
        return "V3"
    return None                                                                 # 5

def check(pp: Params, pk: MPK, beta: Broadcast) -> bool:
    """Check(pk, beta) -> ok or bottom"""
    return check_failure(pp, pk, beta) is None

def arb_check_failure(pp: Params, apk: sig.VerifyKey, beta: Broadcast) -> str | None:
    """The first step of ArbCheck that rejects: "V1", or one of Check's."""
    if not sig.verify(pp, apk, beta.mpk.vector(), beta.sigma):                  # 1 (V1)
        return "V1"
    return check_failure(pp, beta.mpk, beta)                                    # 2

def arb_check(pp: Params, apk: sig.VerifyKey, beta: Broadcast) -> bool:
    """ArbCheck(apk, beta) -> ok or bottom"""
    return arb_check_failure(pp, apk, beta) is None


# ---- 3.5 Receive, and check ----

def _receive(pp: Params, mpk: MPK, sk: SK, beta: Broadcast) -> tuple[bytes | None, str | None]:
    # 1. Trial-decrypt
    K_hat = zipe.dec(pp, sk, beta.ct)
    # 2. Is it for me?
    rho = h_rho(pp, K_hat)
    if mpk.A[0]*rho != beta.mpk.A[0]:
        return None, "miss"
    # 3. Recompute the public key
    pk = mpk.scaled(rho)
    # 4. Check
    failure = check_failure(pp, pk, beta)
    if failure is not None:
        return None, failure
    # 5. Output
    return kdf(pp, K_hat), None

def receive(pp: Params, mpk: MPK, sk: SK, beta: Broadcast) -> bytes | None:
    """Receive(mpk, sk, beta) -> key or bottom, for the member's own issuer's mpk and their key.

    Step 2 reads one element of beta, A_1' = [H_rho(K)]A_1, and uses it only to drop the
    broadcasts that are not for this member: one exponentiation in G2. Everything the member
    concludes comes from step 4, which runs Check against their own [rho]mpk. They never use
    the rest of mpk' or sigma', and do not run (V1): the arbitrator's certificate tells a
    member nothing about their own issuer (5.7)."""
    return _receive(pp, mpk, sk, beta)[0]

def receive_failure(pp: Params, mpk: MPK, sk: SK, beta: Broadcast) -> str | None:
    """Why Receive rejects: "miss" if the broadcast is not for this member, or one of Check's
    steps; None if it outputs the key."""
    return _receive(pp, mpk, sk, beta)[1]
