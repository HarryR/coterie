# The layer an application uses: who holds what, and what they have already checked.
#
#     suite = coterie.bls12_381(l=4)
#     issuer = suite.create_issuer()
#     alice = suite.accept_membership(issuer.public_key, issuer.issue((0, 1, 0, 1)), (0, 1, 0, 1))
#     bob = suite.accept_membership(issuer.public_key, issuer.issue((0, 1, 1, 0)), (0, 1, 1, 0))
#
#     delivery, key = alice.send(depth=2)         # Alice is 0101: depth 2 addresses prefix 01
#     assert bob.receive(delivery) == key         # Bob is 0110
#
# Everything that passes between parties is bytes. Two rules hold throughout:
#   - Accepting a bad credential or certificate RAISES (`Malformed`, `Rejected`): it needs the
#     developer's attention.
#   - A delivery that is for someone else, or damaged, returns None: that is normal operation.
#
# A `Membership` exists only once its credential has been checked against the issuer key, and a
# `CertifiedMembership` only once its certificate has been checked against the arbitrator key,
# so neither check can be skipped or repeated by accident. Nothing here changes the scheme, the
# wire formats or the proofs; it calls coterie.suite.
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Hashable, Iterator, Sequence
from .construction import scheme
from .construction.policy import Id
from .hazmat import sig
from .hazmat.zipe import MPK, MSK, SK, Vec2, ciphertext_sum
from .suite import Certified, Malformed, Rejected, Suite

__all__ = ["Issuer", "Arbitrator", "ArbitratorVerifier", "Membership", "CertifiedMembership", "Keyring", "Match",
           "Malformed", "Rejected"]


def _leaf(suite: Suite, leaf: Sequence[int]) -> Id:
    bits = tuple(leaf)
    if len(bits) != suite.pp.l or any(b not in (0, 1) for b in bits):
        raise ValueError(f"a leaf is {suite.pp.l} bits")
    return bits


@dataclass(frozen=True)
class Issuer:
    """Runs setup once, then issues each member a credential. Holds the master secret, so it
    can read every broadcast under its key. It has no dealings with an arbitrator."""
    suite: Suite
    public_key: bytes
    _msk: MSK = field(repr=False, compare=False)

    @classmethod
    def create(cls, suite: Suite) -> Issuer:
        mpk, msk = scheme.issuer_setup(suite.pp)
        return cls(suite=suite, public_key=suite.encode_public_key(mpk), _msk=msk)

    def issue(self, leaf: Sequence[int]) -> bytes:
        """A credential for one leaf, as bytes for the member. The issuer builds the key vector
        from the leaf itself; it never accepts one from a member."""
        return self.suite.encode_member_key(scheme.issue(self.suite.pp, self._msk, _leaf(self.suite, leaf)))


@dataclass(frozen=True)
class Arbitrator:
    """Certifies issuer public keys. Only certifying needs the secret: checking a broadcast
    takes the public key (`Suite.arbitrator_verifier`)."""
    suite: Suite
    public_key: bytes
    _ask: sig.SigningKey = field(repr=False, compare=False)

    @classmethod
    def create(cls, suite: Suite) -> Arbitrator:
        ask, apk = scheme.arb_setup(suite.pp)
        return cls(suite=suite, public_key=suite.encode_arbitrator_key(apk), _ask=ask)

    def certify(self, issuer_public_key: bytes) -> bytes:
        """A certificate on an issuer public key, as bytes. It is public and not personal:
        any member of that issuer may use a copy. Raises `Malformed` for a bad key."""
        mpk = self.suite.decode_public_key(issuer_public_key)
        return self.suite.encode_certificate(scheme.certify(self.suite.pp, self._ask, mpk))

    def verifier(self) -> ArbitratorVerifier:
        return self.suite.arbitrator_verifier(self.public_key)


@dataclass(frozen=True)
class ArbitratorVerifier:
    """Checks certified broadcasts against an arbitrator's public key."""
    suite: Suite
    _apk: sig.VerifyKey = field(repr=False)

    def failure(self, broadcast: bytes) -> str | None:
        """None if the broadcast passes, else "malformed" or the check that rejected it."""
        return self.suite.arbitrate_failure(self._apk, broadcast)

    def check(self, broadcast: bytes) -> bool:
        return self.failure(broadcast) is None

    def check_and_strip(self, broadcast: bytes) -> bytes | None:
        """The member delivery inside a broadcast that passes, or None. One call, so the result
        of the check cannot be dropped before the broadcast is forwarded. Recipients still run
        their own check. For the byte projection alone, with no check, use `Suite.strip`."""
        return self.suite.strip(broadcast) if self.check(broadcast) else None


@dataclass(frozen=True)
class Membership:
    """One accepted credential: a leaf under one issuer. Made by `Suite.accept_membership` and
    by nothing else. `leaf`, `issuer_public_key` and `credential` are what to store; accepting
    them again restores the membership."""
    suite: Suite
    leaf: Id
    issuer_public_key: bytes
    credential: bytes = field(repr=False)
    _mpk: MPK = field(repr=False, compare=False)
    _sk: SK = field(repr=False, compare=False)

    @classmethod
    def accept(cls, suite: Suite, issuer_public_key: bytes, credential: bytes, expected_leaf: Sequence[int]) -> Membership:
        leaf = _leaf(suite, expected_leaf)
        mpk = suite.decode_public_key(issuer_public_key)
        sk = suite.accept_member_key(mpk, credential, leaf)
        return cls(suite=suite, leaf=leaf, issuer_public_key=issuer_public_key, credential=credential,
                   _mpk=mpk, _sk=sk)

    def send(self, depth: int) -> tuple[bytes, bytes]:
        """(delivery, key), addressed to the members who share the first `depth` bits of this
        leaf: depth 0 is everyone under the issuer, depth l this member alone. The delivery is
        public bytes for members; the key stays local. For direct delivery or a relay that only
        forwards. Each call uses fresh randomness."""
        return self.suite.send(self._mpk, self._sk, depth)

    def receive(self, delivery: bytes) -> bytes | None:
        """The sender's key if the delivery addresses this leaf and its sender was entitled to
        address it, checked against this member's own issuer key. None otherwise: that is the
        routine case, since most deliveries are for someone else."""
        return self.suite.receive(self._mpk, self._sk, delivery)

    def receive_failure(self, delivery: bytes) -> str | None:
        """Why `receive` gave None: "miss", "malformed", or the check that failed. A failed
        check names the check, not who caused it. For diagnostics, not for control flow."""
        return self.suite.receive_failure(self._mpk, self._sk, delivery)

    def for_arbitrator(self, arbitrator_public_key: bytes, certificate: bytes) -> CertifiedMembership:
        """Check, once, a certificate on this membership's issuer key against the arbitrator
        public key the other senders use. Raises `Malformed` or `Rejected`. The result sends
        certified broadcasts; this membership still sends directly."""
        apk = self.suite.decode_arbitrator_key(arbitrator_public_key)
        return CertifiedMembership(membership=self, arbitrator_public_key=arbitrator_public_key,
                                   _certified=self.suite.accept_certificate(apk, self._mpk, certificate))


@dataclass(frozen=True)
class CertifiedMembership:
    """A membership together with a certificate that has been checked for one arbitrator.
    Made by `Membership.for_arbitrator` and by nothing else."""
    membership: Membership
    arbitrator_public_key: bytes
    _certified: Certified = field(repr=False, compare=False)

    def send(self, depth: int) -> tuple[bytes, bytes]:
        """(broadcast, key): the certified form, for a checking arbitrator. The certificate is
        re-randomised locally on every call; nothing is fetched or re-checked."""
        m = self.membership
        return m.suite.send_certified(self._certified, m._sk, depth)


@dataclass(frozen=True)
class Match:
    """A delivery that one local membership accepted. `label` is the application's own name for
    that membership. It says nothing about who sent the delivery or who else can read it."""
    label: Hashable
    key: bytes
    membership: Membership


class Keyring:
    """Several memberships of one suite, tried against a delivery.

    A delivery carries nothing that says which issuer it is under, so a miss costs one trial
    decryption per distinct credential held. The keyring shares what can be shared: the
    delivery is decoded and validated once, the ciphertext sum once per distinct leaf, and a
    credential held under several labels is tried once. The proof is decoded only on a filter
    hit. When the application knows which membership applies, call its `receive` directly."""

    def __init__(self, suite: Suite) -> None:
        self.suite = suite
        self._entries: dict[Hashable, Membership] = {}
        self.trials = 0             # trial decryptions in the most recent scan

    def add(self, label: Hashable, membership: Membership) -> None:
        if membership.suite.name != self.suite.name:
            raise ValueError(f"a {membership.suite.name} membership in a {self.suite.name} keyring")
        if label in self._entries:
            raise ValueError(f"label already in use: {label!r}")
        self._entries[label] = membership

    def remove(self, label: Hashable) -> None:
        del self._entries[label]

    def __len__(self) -> int:
        return len(self._entries)

    def __contains__(self, label: Hashable) -> bool:
        return label in self._entries

    def _scan(self, delivery: bytes) -> Iterator[Match]:
        self.trials = 0
        try:
            a1, ct, rest = self.suite._open(delivery)
        except Malformed:
            return
        if ct.C0[0].is_identity():
            return                  # (V0) would fail for every credential
        sums: dict[Id, Vec2] = {}
        tried: dict[tuple[bytes, bytes], bytes | None] = {}
        for label, m in self._entries.items():
            ident = (m.issuer_public_key, m.credential)
            if ident not in tried:
                if m.leaf not in sums:
                    sums[m.leaf] = ciphertext_sum(ct, m._sk.y)
                self.trials += 1
                tried[ident] = self.suite._attempt(m._mpk, m._sk, a1, ct, rest, C_y=sums[m.leaf])[0]
            key = tried[ident]
            if key is not None:
                yield Match(label=label, key=key, membership=m)

    def receive_first(self, delivery: bytes) -> Match | None:
        """The first local membership, in the order added, that accepts the delivery, or None.
        Stops there: another membership might accept it too (`receive_matches`)."""
        return next(self._scan(delivery), None)

    def receive_matches(self, delivery: bytes) -> list[Match]:
        """Every local membership that accepts the delivery. Tries them all."""
        return list(self._scan(delivery))
