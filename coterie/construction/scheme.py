# paper/README.md section 3: the construction.
#
# One function per algorithm of the draft, with its name, argument order and numbered steps.
# Every function takes the public parameters pp first. "ok or bottom" is a bool, and
# "key or bottom" is the key or None. For each check there is also a `_failure` variant
# that names the first step that rejected, which is what the tests assert on.
#
# Broadcast, Check and Receive take the proof system as a parameter. The scheme's own is the
# subtree proof of proof.py; a policy whose transcript is not written passes a stand-in.
from __future__ import annotations
from dataclasses import dataclass, field, replace
from typing import Sequence
from ..hazmat import sig, zipe
from ..hazmat.curve import FieldElement, G1Point, G2Point, GTPoint, Scalar
from ..hazmat.hashes import derive
from ..hazmat.params import Params
from ..hazmat.zipe import MPK, MSK, SK, Ciphertext, Vec, Vec1, Vec2, add, dot, e, lift, neg, pairs
from .policy import Id, encode, id_bits, key_vector
from .proof import SUBTREE, ProofSystem, SenderProof, Statement, Witness, blocks_of, commitment, committed


@dataclass(frozen=True)
class Delivery:
    """What a member needs of a broadcast, and all that Receive reads: A_1', the first element
    of mpk', and everything outside mpk' and sigma'. A relay can strip a Broadcast down to
    this, and with no arbitrator a sender need send nothing more (3.6, 6.9)."""
    A1: G2Point                     # [rho]A_1. Read only to drop broadcasts that are not for this member
    ct: Ciphertext
    K0: Vec1
    K1: Vec1
    P: tuple[Vec2, ...]             # one pair per block; the draft has one block
    Q: tuple[G1Point, ...]
    S: G2Point
    pi: SenderProof

@dataclass(frozen=True)
class Broadcast:
    """beta = (mpk', sigma', ct, K0', K1', P, Q_1..Q_l, S, pi). The primes are dropped in the
    field names: everything in a broadcast is the sender's re-randomised or blinded version."""
    mpk: MPK                        # [rho]mpk. For the arbitrator; a member reads only A_1' from it
    sigma: sig.Signature | None     # the adapted certificate, for the arbitrator. None if there is none
    ct: Ciphertext
    K0: Vec1
    K1: Vec1
    P: tuple[Vec2, ...]
    Q: tuple[G1Point, ...]
    S: G2Point
    pi: SenderProof

    def for_members(self) -> Delivery:
        return Delivery(A1=self.mpk.A[0], ct=self.ct, K0=self.K0, K1=self.K1, P=self.P, Q=self.Q, S=self.S, pi=self.pi)

@dataclass(frozen=True)
class Draft:
    """A broadcast before its proof: steps 2 to 5 of Broadcast. It holds what a sender must
    never publish, the witness and the derived point, and exists so that tests and other
    policies can build the statement and prove it their own way."""
    mpk: MPK                        # mpk'
    sigma: sig.Signature | None     # sigma'
    stmt: Statement                 # with mpk' as its public key
    witness: Witness = field(repr=False)
    K: GTPoint = field(repr=False)  # the derived point
    key: bytes = field(repr=False)  # KDF(K)

    def broadcast(self, pi: SenderProof) -> Broadcast:
        st = self.stmt
        return Broadcast(mpk=self.mpk, sigma=self.sigma, ct=st.ct, K0=st.K0, K1=st.K1, P=st.P, Q=st.Q, S=st.S, pi=pi)

    def finish(self, pp: Params, *, tag: bytes = b"", proofs: ProofSystem = SUBTREE) -> Broadcast:
        """Steps 6 and 7 of Broadcast: prove, with the proof bound to `tag`, and output.
        A sender who needs `key` before it can say what to bind (an application encrypting its
        message under the key) calls `prepare`, uses `key`, then calls this.

        Call it ONCE per draft. Nothing here stops a second call, which would bind two tags
        under one key; `coterie.roles.Sending.finish` enforces it for applications."""
        return self.broadcast(proofs.prove(pp, replace(self.stmt, tag=tag), self.witness))     # 6, 7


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

def accept_certificate(pp: Params, apk: sig.VerifyKey, mpk: MPK, sigma: sig.Signature) -> bool:
    """AcceptCertificate(apk, mpk, sigma) -> ok or bottom, run once by a member on a certificate
    they are about to send under, however they came by it. The issuer takes no part: it never
    deals with an arbitrator.

    Why: Sig.Adapt rescales whatever it is given. A certificate that verifies comes out as a
    fresh one for [rho]mpk, so two members with different valid certificates look alike. One
    that does not verify keeps its defect, for example a scaled Y_2, and every broadcast under
    it then names whoever was handed it. 2n + 8 pairings, once."""
    return sig.verify(pp, apk, mpk.vector(), sigma)                             # 1


# ---- 3.3 Broadcast ----

def broadcast(pp: Params, mpk: MPK, sigma: sig.Signature | None, sk: SK, j: int, *,
              proofs: ProofSystem = SUBTREE, tag: bytes = b"") -> tuple[Broadcast, bytes]:
    """Broadcast(mpk, sigma, sk, j) -> (beta, key), for the sender's issuer's mpk and its
    certificate sigma, the sender's key sk, and a depth j. A key encapsulation: beta goes to
    the arbitrator, and key is what the members of the addressed subtree will derive.

    With no arbitrator there is no certificate: pass None, and send beta.for_members().
    `tag` is bytes the sender's proof also covers; a verifier has to be given the same."""
    b = id_bits(sk.y)                                                           # 1. Encode
    if len(b) != pp.l or mpk.n != pp.n:
        raise ValueError(f"the key and the issuer's key must be for {pp.l} id bits")
    if not 0 <= j <= pp.l:
        raise ValueError(f"a depth is between 0 and {pp.l}")
    x = encode(b, j)
    return broadcast_vector(pp, mpk, sigma, sk, x, proofs=proofs, tag=tag)

def prepare(pp: Params, mpk: MPK, sigma: sig.Signature | None, sk: SK, x: Sequence[Scalar], *,
            sizes: Sequence[int] | None = None, z: Scalar | None = None, rho: FieldElement | None = None) -> Draft:
    """Steps 2 to 5 of Broadcast, for a ciphertext vector x that is already encoded.

    The draft only ever encodes a subtree on the sender's path. Taking x directly lets tests
    and other policies try anything else. `sizes` splits the committed coordinates into
    blocks, one commitment P per block (the draft has one block). `z` fixes the randomness.

    `rho` is for tier 1 test vectors only: it replaces H_rho(K) with a given blinder, so that
    everything but the step that hashes an element of G_T can be compared between
    implementations. No member's Receive accepts the result."""
    cv = pp.curve
    y = sk.y
    b = tuple(y[:-1])
    blocks = blocks_of([len(b)] if sizes is None else sizes)
    assert blocks[-1].stop == len(b) and len(x) == mpk.n == len(y)

    # 2. Derive
    if z is None:
        z = cv.random_scalar('z', nonzero=True)
    K = zipe.derived_point(pp, mpk, z)
    derived_rho, key = derive(pp, K)            # rho = H_rho(K), key = KDF(K): K is encoded once
    rho = derived_rho if rho is None else rho

    # 3. Re-randomise the issuer
    if sigma is None:
        mpk_, sigma_ = mpk.scaled(rho), None
    else:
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

    stmt = Statement(pk=mpk_, ct=ct, K0=K0_, K1=K1_, P=P, Q=Q, S=S)
    return Draft(mpk=mpk_, sigma=sigma_, stmt=stmt, witness=Witness(s=s, mu=mus, b=b, t=t, f=f, g=g), K=K, key=key)

def broadcast_vector(pp: Params, mpk: MPK, sigma: sig.Signature | None, sk: SK, x: Sequence[Scalar], *,
                     sizes: Sequence[int] | None = None, z: Scalar | None = None,
                     proofs: ProofSystem = SUBTREE, tag: bytes = b"") -> tuple[Broadcast, bytes]:
    """Steps 2 to 7 of Broadcast for an encoded vector x: `prepare`, then prove and output."""
    draft = prepare(pp, mpk, sigma, sk, x, sizes=sizes, z=z)
    return draft.finish(pp, tag=tag, proofs=proofs), draft.key              # 6. Prove, 7. Output

def statement(pk: MPK, beta: Broadcast | Delivery, tag: bytes = b"") -> Statement:
    """stmt for a broadcast, against the public key pk, with the bytes its proof should cover"""
    return Statement(pk=pk, ct=beta.ct, K0=beta.K0, K1=beta.K1, P=beta.P, Q=beta.Q, S=beta.S, tag=tag)


# ---- 3.4 Checking a broadcast ----

def v2(pp: Params, stmt: Statement) -> bool:
    """(V2)  e(K1', A') * e(-G1, T' + S) * e(-K0', W_n' + P) = 1

    With (b) and (c) this is the key equation for the committed vector. On its own anyone can
    satisfy it: choose K0' and K1' and solve for S, which then contains -T'."""
    cv, pk = pp.curve, stmt.pk
    return cv.pairing_check(pairs(stmt.K1, pk.A) + [(-cv.G1, pk.T + stmt.S)] + pairs(neg(stmt.K0), committed(stmt)))

def check_failure(pp: Params, pk: MPK, beta: Broadcast | Delivery, *, proofs: ProofSystem = SUBTREE,
                  tag: bytes = b"") -> str | None:
    """The first step of Check that rejects: "V0", "V2", "V3", or None if it accepts. A proof
    made for another tag fails (V3)."""
    if beta.ct.C0[0].is_identity():                                             # 1 (V0)
        return "V0"
    stmt = statement(pk, beta, tag)                                           # 3
    if not v2(pp, stmt):                                                        # 2 (V2)
        return "V2"
    if not proofs.verify(pp, stmt, beta.pi):                                    # 4 (V3)
        return "V3"
    return None                                                                 # 5

def check(pp: Params, pk: MPK, beta: Broadcast | Delivery, *, proofs: ProofSystem = SUBTREE, tag: bytes = b"") -> bool:
    """Check(pk, beta) -> ok or bottom"""
    return check_failure(pp, pk, beta, proofs=proofs, tag=tag) is None

def arb_check_failure(pp: Params, apk: sig.VerifyKey, beta: Broadcast, *, proofs: ProofSystem = SUBTREE,
                      tag: bytes = b"") -> str | None:
    """The first step of ArbCheck that rejects: "V1", or one of Check's."""
    if beta.sigma is None or not sig.verify(pp, apk, beta.mpk.vector(), beta.sigma):    # 1 (V1)
        return "V1"
    return check_failure(pp, beta.mpk, beta, proofs=proofs, tag=tag)        # 2

def arb_check(pp: Params, apk: sig.VerifyKey, beta: Broadcast, *, proofs: ProofSystem = SUBTREE, tag: bytes = b"") -> bool:
    """ArbCheck(apk, beta) -> ok or bottom"""
    return arb_check_failure(pp, apk, beta, proofs=proofs, tag=tag) is None


# ---- 3.5 Receive, and check ----

@dataclass(frozen=True)
class Trial:
    """What a member gets from the ciphertext alone, before looking at anything else: steps 1
    and 2 of Receive up to the comparison. `A1` is the A_1' this member expects to see if the
    broadcast is for them."""
    rho: Scalar = field(repr=False)
    key: bytes = field(repr=False)
    A1: G2Point

def trial(pp: Params, mpk: MPK, sk: SK, ct: Ciphertext, *, C_y: Vec2 | None = None) -> Trial:
    # 1. Trial-decrypt
    K_hat = zipe.dec(pp, sk, ct, C_y=C_y)
    # 2. Is it for me?  (the comparison is in `complete`)
    rho, key = derive(pp, K_hat)                # K^ is encoded once, for H_rho and for KDF
    return Trial(rho=rho, key=key, A1=mpk.A[0]*rho)

def accept(pp: Params, mpk: MPK, t: Trial, beta: Delivery, proofs: ProofSystem = SUBTREE,
           tag: bytes = b"") -> tuple[Statement | None, str | None]:
    """The rest of Receive, given the trial: (the statement that was verified, None), or
    (None, why not). The statement is against this member's own [rho]mpk; statements a sender
    proves about its broadcast afterwards (coterie.construction.gauge) are checked against it."""
    if t.A1 != beta.A1:
        return None, "miss"
    # 3. Recompute the public key
    pk = mpk.scaled(t.rho, A1=t.A1)             # 2l + 6 more exponentiations: A1 is reused
    # 4. Check
    failure = check_failure(pp, pk, beta, proofs=proofs, tag=tag)
    if failure is not None:
        return None, failure
    return statement(pk, beta, tag), None

def complete(pp: Params, mpk: MPK, t: Trial, beta: Delivery, proofs: ProofSystem = SUBTREE,
             tag: bytes = b"") -> tuple[bytes | None, str | None]:
    """The rest of Receive, given the trial: (key, None), or (None, why not)."""
    stmt, failure = accept(pp, mpk, t, beta, proofs, tag)
    return (t.key if stmt is not None else None), failure                       # 5. Output

def _receive(pp: Params, mpk: MPK, sk: SK, beta: Broadcast | Delivery, proofs: ProofSystem,
             tag: bytes = b"") -> tuple[bytes | None, str | None]:
    if isinstance(beta, Broadcast):
        beta = beta.for_members()               # a member reads nothing else of it
    return complete(pp, mpk, trial(pp, mpk, sk, beta.ct), beta, proofs, tag)

def receive(pp: Params, mpk: MPK, sk: SK, beta: Broadcast | Delivery, *, proofs: ProofSystem = SUBTREE,
            tag: bytes = b"") -> bytes | None:
    """Receive(mpk, sk, beta) -> key or bottom, for the member's own issuer's mpk and their key.

    Takes a whole broadcast or the member's form of one; it reads only the latter. Step 2
    uses one element, A_1' = [H_rho(K)]A_1, and only to drop the broadcasts that are not for
    this member: one exponentiation in G2. Everything the member concludes comes from step 4,
    which runs Check against their own [rho]mpk. They do not run (V1): the arbitrator's
    certificate tells a member nothing about their own issuer (5.7).

    `tag` is what the sender's proof must also cover: the key comes out only if the sender
    used exactly this tag."""
    return _receive(pp, mpk, sk, beta, proofs, tag)[0]

def receive_failure(pp: Params, mpk: MPK, sk: SK, beta: Broadcast | Delivery, *, proofs: ProofSystem = SUBTREE,
                    tag: bytes = b"") -> str | None:
    """Why Receive rejects: "miss" if the broadcast is not for this member, or one of Check's
    steps; None if it outputs the key."""
    return _receive(pp, mpk, sk, beta, proofs, tag)[1]
