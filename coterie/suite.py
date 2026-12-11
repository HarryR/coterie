# A suite: one named instantiation of the scheme, working on bytes.
#
# This is the layer to build on. coterie.hazmat and coterie.construction follow the paper on
# objects that they trust; a Suite fixes a curve, an id length and the hashes under one name,
# gives every object that crosses a wire a byte encoding, and validates everything it reads
# back before the construction sees it.
#
#     suite = coterie.suite.bn254(l=16)                 # "coterie/v0/bn254/subtree/l=16"
#     member_key = suite.accept_member_key(issuer_public_key, key_bytes, my_id)      # once
#     delivery, key = suite.send(issuer_public_key, member_key, depth=4)
#     key = suite.receive(issuer_public_key, member_key, delivery)       # the same key, or None
#
# Two things reach a member from elsewhere and are checked once, on arrival, before anything is
# sent with them: their key (`accept_member_key`) and, to send through a checking arbitrator, a
# certificate on their issuer's key (`accept_certificate`). Both raise `Rejected` on failure.
#
# Two forms of a broadcast travel. The full one goes to an arbitrator, if there is one. The
# member form, a "delivery", is all a member reads; `strip` cuts one from the other without
# any group operation. With no arbitrator a sender emits the delivery directly.
#
# v0: none of these encodings is stable.
from __future__ import annotations
from dataclasses import dataclass
from typing import TYPE_CHECKING, Sequence
from .construction import scheme
from .construction.policy import Id, key_vector
from .construction.proof import BitProof, Proof, Statement
from .construction.scheme import Broadcast, Delivery
from .hazmat import sig
from .hazmat.curve import G1Point, G2Point, Scalar, WireCurve
from .hazmat.params import Params, params
from .hazmat.zipe import MPK, SK, Ciphertext, Vec2

if TYPE_CHECKING:
    from .roles import Arbitrator, ArbitratorVerifier, Issuer, Keyring, Membership


class Malformed(ValueError):
    """Bytes that are not the encoding of what they were supposed to be: the wrong length, a
    point off the curve or outside the group, a scalar out of range, a non-canonical form."""


class Rejected(ValueError):
    """Well-formed, but it failed the check a member runs before relying on it: a key that is
    not for this id under this issuer, or a certificate that does not verify."""


@dataclass(frozen=True)
class Certified:
    """An issuer's public key with a certificate on it that a member has checked against one
    arbitrator's key. Made by `Suite.accept_certificate` and by nothing else; `send_certified`
    takes only this, so the check happens once and cannot be skipped."""
    apk: sig.VerifyKey
    mpk: MPK
    sigma: sig.Signature


class _Reader:
    def __init__(self, curve: type[WireCurve] | WireCurve, data: bytes, expected: int, what: str) -> None:
        if len(data) != expected:
            raise Malformed(f"{what}: {len(data)} bytes, expected {expected}")
        self.curve, self.data, self.at = curve, data, 0

    def take(self, n: int) -> bytes:
        chunk = self.data[self.at:self.at + n]
        self.at += n
        return chunk

    def g1(self) -> G1Point:
        try:
            return self.curve.decode_g1(self.take(self.curve.G1_BYTES))
        except ValueError as err:
            raise Malformed(f"G1 point: {err}") from None

    def g2(self) -> G2Point:
        try:
            return self.curve.decode_g2(self.take(self.curve.G2_BYTES))
        except ValueError as err:
            raise Malformed(f"G2 point: {err}") from None

    def scalar(self) -> Scalar:
        try:
            return self.curve.decode_scalar(self.take(self.curve.SCALAR_BYTES))
        except ValueError as err:
            raise Malformed(f"scalar: {err}") from None

    def pair1(self) -> tuple[G1Point, G1Point]:
        return (self.g1(), self.g1())

    def pair2(self) -> tuple[G2Point, G2Point]:
        return (self.g2(), self.g2())


@dataclass(frozen=True)
class Suite:
    pp: Params
    curve: WireCurve

    @property
    def name(self) -> str:
        return self.pp.suite.decode()

    # ---- sizes, all fixed by the suite ----

    @property
    def _g1(self) -> int: return self.curve.G1_BYTES
    @property
    def _g2(self) -> int: return self.curve.G2_BYTES
    @property
    def _sc(self) -> int: return self.curve.SCALAR_BYTES

    @property
    def public_key_size(self) -> int:
        return (2*self.pp.n + 5)*self._g2

    @property
    def certificate_size(self) -> int:
        return 2*self._g2 + self._g1

    @property
    def member_key_size(self) -> int:
        return (self.pp.l + 7)//8 + 4*self._g1

    @property
    def ciphertext_size(self) -> int:
        return (2*self.pp.n + 2)*self._g2

    @property
    def proof_size(self) -> int:
        return (9*self.pp.l + 8)*self._sc

    @property
    def _rest_size(self) -> int:
        """Everything in a broadcast outside mpk' and sigma'."""
        return self.ciphertext_size + 4*self._g1 + 2*self._g2 + self.pp.l*self._g1 + self._g2 + self.proof_size

    @property
    def delivery_size(self) -> int:
        return self._g2 + self._rest_size

    @property
    def broadcast_size(self) -> int:
        return self.public_key_size + self.certificate_size + self._rest_size

    # ---- keys and certificates ----

    def _enc(self, *elements: G1Point | G2Point | Scalar) -> bytes:
        return b"".join(self.curve.encode(e) for e in elements)

    @staticmethod
    def _sized(out: bytes, size: int, what: str) -> bytes:
        """Encoders refuse an object made for another id length: the bytes carry no length, so
        another suite would read them back as something else."""
        if len(out) != size:
            raise ValueError(f"{what}: not an object of this suite ({len(out)} bytes, expected {size})")
        return out

    def encode_public_key(self, mpk: MPK) -> bytes:
        return self._sized(self._enc(*mpk.vector()), self.public_key_size, "public key")

    def decode_public_key(self, data: bytes) -> MPK:
        """An issuer's public key. No element may be the identity (Setup, step 9)."""
        r = _Reader(self.curve, data, self.public_key_size, "public key")
        M = [r.g2() for _ in range(2*self.pp.n + 5)]
        if any(M_i.is_identity() for M_i in M):
            raise Malformed("public key: an element is the identity")
        return MPK.from_vector(M)

    def encode_certificate(self, sigma: sig.Signature) -> bytes:
        return self._enc(sigma.Z, sigma.Y1, sigma.Y2)

    def decode_certificate(self, data: bytes) -> sig.Signature:
        r = _Reader(self.curve, data, self.certificate_size, "certificate")
        return sig.Signature(Z=r.g2(), Y1=r.g1(), Y2=r.g2())

    def encode_arbitrator_key(self, apk: sig.VerifyKey) -> bytes:
        return self._sized(self._enc(*apk), (2*self.pp.n + 5)*self._g1, "arbitrator key")

    def decode_arbitrator_key(self, data: bytes) -> sig.VerifyKey:
        h = 2*self.pp.n + 5
        r = _Reader(self.curve, data, h*self._g1, "arbitrator key")
        return tuple(r.g1() for _ in range(h))

    def encode_member_key(self, sk: SK) -> bytes:
        """The id as bits, most significant first and zero-padded to whole bytes, then K0, K1."""
        b = scheme.id_bits(sk.y)
        if len(b) != self.pp.l:
            raise ValueError(f"member key: its id has {len(b)} bits, this suite has {self.pp.l}")
        packed = int("".join(str(b_i) for b_i in b) or "0", 2).to_bytes((self.pp.l + 7)//8, 'big')
        return packed + self._enc(*sk.K0, *sk.K1)

    def decode_member_key(self, data: bytes) -> SK:
        r = _Reader(self.curve, data, self.member_key_size, "member key")
        nbytes, l = (self.pp.l + 7)//8, self.pp.l
        packed = int.from_bytes(r.take(nbytes), 'big')
        if packed >> l:
            raise Malformed("member key: id has more than l bits")
        b: Id = tuple(packed >> (l - 1 - i) & 1 for i in range(l))
        return SK(y=key_vector(b), K0=r.pair1(), K1=r.pair1())

    # ---- broadcasts ----

    def _encode_rest(self, beta: Broadcast | Delivery) -> bytes:
        pi = beta.pi
        if not isinstance(pi, Proof) or len(beta.P) != 1:
            raise ValueError("only a subtree broadcast with its proof has a wire form")
        scalars: list[Scalar] = [pi.c, *pi.common]
        for bit in pi.bits:
            scalars += [bit.d1, bit.d2, *bit.z[0], *bit.z[1], *bit.z[2]]
        return self._enc(*beta.ct.C0, *(C_ij for C_i in beta.ct.C for C_ij in C_i), *beta.K0, *beta.K1,
                         *beta.P[0], *beta.Q, beta.S, *scalars)

    def _decode_ciphertext(self, data: bytes) -> Ciphertext:
        r = _Reader(self.curve, data, self.ciphertext_size, "ciphertext")
        return Ciphertext(C0=r.pair2(), C=tuple(r.pair2() for _ in range(self.pp.n)))

    def _decode_after_ciphertext(self, data: bytes, A1: G2Point, ct: Ciphertext) -> Delivery:
        l = self.pp.l
        r = _Reader(self.curve, data, self._rest_size - self.ciphertext_size, "broadcast")
        K0, K1, P = r.pair1(), r.pair1(), r.pair2()
        Q = tuple(r.g1() for _ in range(l))
        S = r.g2()
        c = r.scalar()
        common = tuple(r.scalar() for _ in range(2*l + 7))
        bits = tuple(BitProof(d1=r.scalar(), d2=r.scalar(),
                              z=((r.scalar(), r.scalar()), (r.scalar(), r.scalar()), (r.scalar(),)))
                     for _ in range(l))
        return Delivery(A1=A1, ct=ct, K0=K0, K1=K1, P=(P,), Q=Q, S=S, pi=Proof(c=c, common=common, bits=bits))

    def encode_delivery(self, delivery: Delivery) -> bytes:
        """A_1', then the ciphertext, K0', K1', P, Q_1..Q_l, S, and the proof's 9l + 8 scalars."""
        return self._sized(self._enc(delivery.A1) + self._encode_rest(delivery), self.delivery_size, "delivery")

    def decode_delivery(self, data: bytes) -> Delivery:
        if len(data) != self.delivery_size:
            raise Malformed(f"delivery: {len(data)} bytes, expected {self.delivery_size}")
        A1 = _Reader(self.curve, data[:self._g2], self._g2, "delivery").g2()
        ct_end = self._g2 + self.ciphertext_size
        ct = self._decode_ciphertext(data[self._g2:ct_end])
        return self._decode_after_ciphertext(data[ct_end:], A1, ct)

    def encode_broadcast(self, beta: Broadcast) -> bytes:
        """mpk' as its 2n + 5 elements, the certificate, then everything a delivery has after A_1'."""
        if beta.sigma is None:
            raise ValueError("a broadcast for an arbitrator carries a certificate")
        return self._sized(self.encode_public_key(beta.mpk) + self.encode_certificate(beta.sigma) + self._encode_rest(beta),
                           self.broadcast_size, "broadcast")

    def decode_broadcast(self, data: bytes) -> Broadcast:
        if len(data) != self.broadcast_size:
            raise Malformed(f"broadcast: {len(data)} bytes, expected {self.broadcast_size}")
        a, b = self.public_key_size, self.public_key_size + self.certificate_size
        r = _Reader(self.curve, data[:a], a, "public key")
        mpk = MPK.from_vector([r.g2() for _ in range(2*self.pp.n + 5)])     # identities are (V1)'s to reject
        sigma = self.decode_certificate(data[a:b])
        ct = self._decode_ciphertext(data[b:b + self.ciphertext_size])
        d = self._decode_after_ciphertext(data[b + self.ciphertext_size:], mpk.A[0], ct)
        return Broadcast(mpk=mpk, sigma=sigma, ct=d.ct, K0=d.K0, K1=d.K1, P=d.P, Q=d.Q, S=d.S, pi=d.pi)

    def strip(self, broadcast: bytes) -> bytes:
        """The delivery inside a broadcast: A_1' and everything after the certificate. A relay
        does this by slicing, with no group operation and without learning anything."""
        if len(broadcast) != self.broadcast_size:
            raise Malformed(f"broadcast: {len(broadcast)} bytes, expected {self.broadcast_size}")
        return broadcast[:self._g2] + broadcast[self.public_key_size + self.certificate_size:]

    # ---- what a member checks once, on arrival ----

    def accept_member_key(self, mpk: MPK, key: bytes, b: Id) -> SK:
        """AcceptKey on bytes, run once when a member receives their key: it decodes, is for
        their own id `b`, and verifies against their issuer's public key. Raises otherwise."""
        sk = self.decode_member_key(key)
        if not scheme.accept_key(self.pp, mpk, sk, tuple(b)):
            raise Rejected("member key: not a key for this id under this issuer")
        return sk

    def accept_certificate(self, apk: sig.VerifyKey, mpk: MPK, certificate: bytes) -> Certified:
        """AcceptCertificate on bytes, run once before sending under a certificate, wherever it
        came from. `apk` has to be the arbitrator key the other senders use. Raises otherwise.
        See `scheme.accept_certificate` for what an unchecked certificate can do."""
        sigma = self.decode_certificate(certificate)
        if not scheme.accept_certificate(self.pp, apk, mpk, sigma):
            raise Rejected("certificate: does not verify for this issuer key under this arbitrator key")
        return Certified(apk=apk, mpk=mpk, sigma=sigma)

    # ---- the three things done with broadcasts, on bytes ----

    # `tag` throughout: bytes the sender's proof also covers, normally the application's
    # encrypted message. Whoever checks has to be given the same bytes; with others the proof
    # fails. Empty when there is no tag.

    def _begin(self, mpk: MPK, sk: SK, depth: int, certified: Certified | None = None) -> scheme.Draft:
        """The first half of a broadcast: everything but the proof. The result holds the key and
        the witness. Not public: nothing here stops a draft being finished twice, which would
        put two tags under one key. Applications use `Membership.begin`, which finishes once."""
        b = scheme.id_bits(sk.y)
        if len(b) != self.pp.l or mpk.n != self.pp.n:
            raise ValueError(f"the key and the issuer's key must be for {self.pp.l} id bits")
        if not 0 <= depth <= self.pp.l:
            raise ValueError(f"a depth is between 0 and {self.pp.l}")
        if certified is not None and certified.mpk != mpk:
            raise ValueError("the certificate is on another issuer key")
        return scheme.prepare(self.pp, mpk, None if certified is None else certified.sigma, sk, scheme.encode(b, depth))

    def _finish(self, draft: scheme.Draft, tag: bytes = b"") -> bytes:
        """The second half: prove, bound to `tag`, and encode. A delivery if the broadcast
        was begun without a certificate, else the certified broadcast."""
        beta = draft.finish(self.pp, tag=tag)
        return self.encode_delivery(beta.for_members()) if beta.sigma is None else self.encode_broadcast(beta)

    def send(self, mpk: MPK, sk: SK, depth: int, tag: bytes = b"") -> tuple[bytes, bytes]:
        """Broadcast with no arbitrator: (delivery, key)."""
        draft = self._begin(mpk, sk, depth)
        return self._finish(draft, tag), draft.key

    def send_certified(self, certified: Certified, sk: SK, depth: int, tag: bytes = b"") -> tuple[bytes, bytes]:
        """Broadcast through an arbitrator: (broadcast, key). `strip` gives the delivery. Takes
        the result of `accept_certificate`, so an unchecked certificate cannot be sent under."""
        draft = self._begin(certified.mpk, sk, depth, certified)
        return self._finish(draft, tag), draft.key

    def arbitrate_failure(self, apk: sig.VerifyKey, broadcast: bytes, tag: bytes = b"") -> str | None:
        """ArbCheck on bytes: None if accepted, else "malformed" or the step that rejected."""
        try:
            beta = self.decode_broadcast(broadcast)
        except Malformed:
            return "malformed"
        return scheme.arb_check_failure(self.pp, apk, beta, tag=tag)

    def arbitrate(self, apk: sig.VerifyKey, broadcast: bytes, tag: bytes = b"") -> bool:
        return self.arbitrate_failure(apk, broadcast, tag) is None

    def _open(self, delivery: bytes) -> tuple[bytes, Ciphertext, bytes]:
        """What every trial of one delivery shares: A_1' as bytes, the ciphertext, validated,
        and the undecoded rest. Raises Malformed. Most deliveries are for someone else, so
        nothing after the ciphertext is decoded until a filter hit."""
        if len(delivery) != self.delivery_size:
            raise Malformed(f"delivery: {len(delivery)} bytes, expected {self.delivery_size}")
        ct_end = self._g2 + self.ciphertext_size
        return delivery[:self._g2], self._decode_ciphertext(delivery[self._g2:ct_end]), delivery[ct_end:]

    def _attempt(self, mpk: MPK, sk: SK, a1: bytes, ct: Ciphertext, rest: bytes, *, tag: bytes = b"",
                 C_y: Vec2 | None = None) -> tuple[bytes | None, str | None, Statement | None]:
        """One key against an opened delivery: (key, None, the verified statement), or
        (None, why not, None). The comparison with A_1' is on encodings, which are canonical."""
        t = scheme.trial(self.pp, mpk, sk, ct, C_y=C_y)
        if self.curve.encode(t.A1) != a1:
            return None, "miss", None
        try:
            beta = self._decode_after_ciphertext(rest, t.A1, ct)
        except Malformed:
            return None, "malformed", None
        stmt, failure = scheme.accept(self.pp, mpk, t, beta, tag=tag)
        return (t.key if stmt is not None else None), failure, stmt

    def _receive(self, mpk: MPK, sk: SK, delivery: bytes, tag: bytes = b"") -> tuple[bytes | None, str | None, Statement | None]:
        try:
            a1, ct, rest = self._open(delivery)
        except Malformed:
            return None, "malformed", None
        return self._attempt(mpk, sk, a1, ct, rest, tag=tag)

    def receive(self, mpk: MPK, sk: SK, delivery: bytes, tag: bytes = b"") -> bytes | None:
        """Receive on bytes: the encapsulated key if this delivery is for the member, its
        sender was authorised and bound exactly `tag`, checked against the member's own
        issuer's key; else None."""
        return self._receive(mpk, sk, delivery, tag)[0]

    def receive_failure(self, mpk: MPK, sk: SK, delivery: bytes, tag: bytes = b"") -> str | None:
        """Why `receive` gave None: "miss" (not for this member, the routine case), "malformed",
        or the step of Check that rejected. A failed check says which check failed and nothing
        about who caused it: a change made in transit to an honest delivery gives the same."""
        return self._receive(mpk, sk, delivery, tag)[1]

    # ---- what an application holds: see coterie/roles.py ----

    def create_issuer(self) -> "Issuer":
        """A new issuer: runs setup, then issues credentials."""
        from .roles import Issuer
        return Issuer.create(self)

    def create_arbitrator(self) -> "Arbitrator":
        """A new arbitrator: certifies issuer public keys."""
        from .roles import Arbitrator
        return Arbitrator.create(self)

    def accept_membership(self, issuer_public_key: bytes, credential: bytes, expected_leaf: Sequence[int]) -> "Membership":
        """What a member does once with the credential it was issued: check that it decodes, is
        for `expected_leaf`, and verifies against the issuer public key the member trusts.
        Raises `Malformed` or `Rejected`; on success the membership sends and receives."""
        from .roles import Membership
        return Membership.accept(self, issuer_public_key, credential, expected_leaf)

    def arbitrator_verifier(self, arbitrator_public_key: bytes) -> "ArbitratorVerifier":
        """Checks broadcasts with the arbitrator's PUBLIC key; certifying needs the secret."""
        from .roles import ArbitratorVerifier
        return ArbitratorVerifier(self, self.decode_arbitrator_key(arbitrator_public_key))

    def keyring(self) -> "Keyring":
        """Several memberships of this suite, tried against one delivery with shared work."""
        from .roles import Keyring
        return Keyring(self)


def suite(curve: WireCurve, l: int) -> Suite:
    return Suite(pp=params(curve, l), curve=curve)

def bn254(l: int, seed: bytes | None = None) -> Suite:
    """coterie/v0/bn254/subtree/l=<l>. `seed` makes every random choice reproducible, for test vectors only."""
    from .hazmat.curve.bn254 import BN254
    return suite(BN254(seed), l)

def bls12_381(l: int, seed: bytes | None = None) -> Suite:
    """coterie/v0/bls12-381/subtree/l=<l>"""
    from .hazmat.curve.bls12_381 import BLS12_381
    return suite(BLS12_381(seed), l)
