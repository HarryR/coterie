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
from .construction import gauge, scheme
from .construction.policy import Id
from .construction.proof import Statement
from .hazmat import sig
from .hazmat.zipe import MPK, MSK, SK, Vec2, ciphertext_sum
from .suite import Certified, Malformed, Rejected, Suite

__all__ = ["Issuer", "Arbitrator", "ArbitratorVerifier", "Membership", "CertifiedMembership", "Keyring", "Match",
           "Sending", "Opened", "Shown",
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

    def failure(self, broadcast: bytes, tag: bytes = b"") -> str | None:
        """None if the broadcast passes, else "malformed" or the check that rejected it.
        `tag` is what the sender bound its proof to, normally the encrypted message that
        travels with the broadcast."""
        return self.suite.arbitrate_failure(self._apk, broadcast, tag)

    def check(self, broadcast: bytes, tag: bytes = b"") -> bool:
        return self.failure(broadcast, tag) is None

    def check_and_strip(self, broadcast: bytes, tag: bytes = b"") -> bytes | None:
        """The member delivery inside a broadcast that passes, or None. One call, so the result
        of the check cannot be dropped before the broadcast is forwarded. Recipients still run
        their own check. For the byte projection alone, with no check, use `Suite.strip`."""
        return self.suite.strip(broadcast) if self.check(broadcast, tag) else None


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

    def send(self, depth: int, tag: bytes = b"") -> tuple[bytes, bytes]:
        """(delivery, key), addressed to the members who share the first `depth` bits of this
        leaf: depth 0 is everyone under the issuer, depth l this member alone. The delivery is
        public bytes for members; the key stays local. For direct delivery or a relay that only
        forwards. Each call uses fresh randomness. `tag` is bytes the sender's proof also
        covers; to bind a message encrypted under the key itself, use `begin`."""
        return self.suite.send(self._mpk, self._sk, depth, tag)

    def begin(self, depth: int) -> Sending:
        """Start a broadcast and get its key before anything is sent. The result can prove
        statements about the broadcast, and `finish` binds the sender's proof to the
        application's encrypted message."""
        return Sending(self, depth, self.suite._begin(self._mpk, self._sk, depth))

    def open(self, delivery: bytes, tag: bytes = b"") -> Opened | None:
        """What `receive` does, returning a handle in place of the bare key: it holds the key
        and checks statements the sender proved about this broadcast. None unless the delivery
        addresses this leaf, its sender was entitled to address it, and the sender's proof is
        bound to exactly `tag`."""
        key, _, stmt = self.suite._receive(self._mpk, self._sk, delivery, tag)
        return None if key is None or stmt is None else Opened(key=key, membership=self, _stmt=stmt)

    def receive(self, delivery: bytes, tag: bytes = b"") -> bytes | None:
        """The sender's key if the delivery addresses this leaf and its sender was entitled to
        address it, checked against this member's own issuer key. None otherwise: that is the
        routine case, since most deliveries are for someone else. With `tag`, the key comes
        out only if the same member who sent the broadcast used exactly that tag."""
        return self.suite.receive(self._mpk, self._sk, delivery, tag)

    def receive_failure(self, delivery: bytes, tag: bytes = b"") -> str | None:
        """Why `receive` gave None: "miss", "malformed", or the check that failed. A failed
        check names the check, not who caused it. For diagnostics, not for control flow."""
        return self.suite.receive_failure(self._mpk, self._sk, delivery, tag)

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

    def send(self, depth: int, tag: bytes = b"") -> tuple[bytes, bytes]:
        """(broadcast, key): the certified form, for a checking arbitrator. The certificate is
        re-randomised locally on every call; nothing is fetched or re-checked."""
        m = self.membership
        return m.suite.send_certified(self._certified, m._sk, depth, tag)

    def begin(self, depth: int) -> Sending:
        """As `Membership.begin`; `finish` then gives the certified broadcast."""
        m = self.membership
        return Sending(m, depth, m.suite._begin(m._mpk, m._sk, depth, self._certified))


# ---- statements a sender proves about its own broadcast (coterie/construction/gauge.py) ----
#
# paper/README.md, "Gauges: showing reach and origin". A recipient who accepts a delivery learns that some member of their
# issuer sent it and that they can read it, and nothing about how wide the audience is or where
# the sender sits. A sender can choose to prove more. The proofs are bytes for the application
# to put inside its encrypted message; `Opened.shown` checks them.

_NO_WIDER, _AT_LEAST_AS_WIDE, _ORIGIN = 1, 2, 3

@dataclass(frozen=True)
class Shown:
    """One statement a sender proved about a broadcast, as verified by a recipient.

    kind "no wider than":       the audience, and so the sender, is inside the recipient's
                                level-`level` group (they share its first `level` bits)
    kind "at least as wide as": the recipient's whole level-`level` group can read it
    kind "origin":              the sender's first `level` id bits are `bits`

    Level 0 is everyone under the issuer; level l is a single member."""
    kind: str
    level: int
    bits: tuple[int, ...] | None = None


class Sending:
    """A broadcast that has a key but has not been sent. Made by `Membership.begin` or
    `CertifiedMembership.begin`.

        sending = alice.begin(depth=2)
        gauge = sending.no_wider_than(1)                    # optional proofs, for the message
        sealed = my_aead(sending.key, gauge + plaintext)    # the application's own encryption
        delivery = sending.finish(tag=sealed)             # the proof now covers `sealed`

    A receiver calls `open(delivery, tag=sealed)`: it accepts only if the member who made the
    broadcast used exactly that message as its tag."""

    def __init__(self, membership: Membership, depth: int, draft: scheme.Draft) -> None:
        self._m, self.depth, self._draft = membership, depth, draft
        self._finished = False

    def __repr__(self) -> str:
        return f"Sending(depth={self.depth}, finished={self._finished})"     # never the key or the witness

    def __copy__(self) -> Sending:
        raise TypeError("a pending broadcast cannot be copied: it is finished once")

    def __deepcopy__(self, memo: object) -> Sending:
        raise TypeError("a pending broadcast cannot be copied: it is finished once")

    def __reduce__(self) -> str:
        raise TypeError("a pending broadcast cannot be copied or stored: it is finished once")

    @property
    def key(self) -> bytes:
        return self._draft.key

    @staticmethod
    def _header(kind: int, level: int) -> bytes:
        """The start of every gauge record: one kind byte and the level in two bytes."""
        if not 0 <= level <= 0xFFFF:
            raise ValueError("a gauge record carries a level up to 65535")
        return bytes([kind]) + level.to_bytes(2, 'little')

    def _equal_exponent(self, kind: int, level: int, proof: gauge.EqualExponent) -> bytes:
        enc = self._m.suite.curve.encode
        return self._header(kind, level) + enc(proof.c) + enc(proof.z)

    def no_wider_than(self, level: int) -> bytes:
        """Proof that the audience is no wider than this member's level-`level` group. Any
        level from 1 up to the depth being sent to: proving a shallower level than the truth
        reveals less. Shows recipients that the sender is in that group with them."""
        if not 1 <= level <= self.depth:
            raise ValueError(f"this broadcast is to depth {self.depth}: it is no wider than levels 1 to {self.depth}")
        pp, d = self._m.suite.pp, self._draft
        return self._equal_exponent(_NO_WIDER, level, gauge.prove_no_wider(pp, d.stmt, d.witness, level))

    def at_least_as_wide_as(self, level: int) -> bytes:
        """Proof that the whole level-`level` group around the recipient can read this. Any
        level from the depth being sent to up to l - 1."""
        l = self._m.suite.pp.l
        if not self.depth <= level < l:
            raise ValueError(f"this broadcast is to depth {self.depth}: it is at least as wide as levels {self.depth} to {l - 1}")
        pp, d = self._m.suite.pp, self._draft
        return self._equal_exponent(_AT_LEAST_AS_WIDE, level, gauge.prove_at_least_as_wide(pp, d.stmt, d.witness, level))

    def exact_reach(self) -> bytes:
        """Both proofs at the depth being sent to: recipients learn the audience exactly."""
        l = self._m.suite.pp.l
        return ((self.no_wider_than(self.depth) if self.depth >= 1 else b"")
                + (self.at_least_as_wide_as(self.depth) if self.depth < l else b""))

    def origin(self, level: int) -> bytes:
        """Proof that the sender's first `level` id bits are what they are, whatever the reach.
        Everyone who is given it learns which level-`level` group the sender is in."""
        suite = self._m.suite
        deepest = min(suite.pp.l, gauge.MAX_ORIGIN_LEVEL)
        if not 1 <= level <= deepest:
            raise ValueError(f"a level is between 1 and {deepest}")
        bits, T = gauge.open_origin(suite.pp, self._draft.witness, level)
        packed = int("".join(str(b) for b in bits), 2).to_bytes((level + 7)//8, 'big')
        return self._header(_ORIGIN, level) + packed + suite.curve.encode(T)

    def finish(self, tag: bytes = b"") -> bytes:
        """The delivery, or the certified broadcast if begun from a certified membership, with
        the sender's proof bound to `tag`. Once only."""
        if self._finished:
            raise ValueError("this broadcast has been finished: begin another")
        self._finished = True
        return self._m.suite._finish(self._draft, tag)


@dataclass(frozen=True)
class Opened:
    """An accepted delivery: its key, and a check for statements its sender proved about it.
    Made by `Membership.open` and by a keyring match."""
    key: bytes = field(repr=False)
    membership: Membership
    _stmt: Statement = field(repr=False, compare=False)

    def shown(self, proofs: bytes) -> list[Shown] | None:
        """The statements in `proofs` (the bytes from `Sending.no_wider_than` and the like,
        one after another), if every one of them verifies for this delivery. None if any does
        not, or the bytes are not well formed: then nothing has been shown.

        What this establishes is that each statement is TRUE of this broadcast, wherever the
        bytes came from. That the sender chose to show them with this message is a separate
        fact: it holds when the bytes were read from the sealed message that `open` was given
        as `tag`, because the sender's proof covers that message."""
        suite = self.membership.suite
        pp, size, leaf = suite.pp, suite.curve.SCALAR_BYTES, self.membership.leaf
        out: list[Shown] = []
        at = 0
        try:
            while at < len(proofs):
                kind, level = proofs[at], int.from_bytes(proofs[at + 1:at + 3], 'little')
                at += 3
                if kind in (_NO_WIDER, _AT_LEAST_AS_WIDE):
                    if len(proofs) < at + 2*size:
                        return None
                    proof = gauge.EqualExponent(c=suite.curve.decode_scalar(proofs[at:at + size]),
                                                z=suite.curve.decode_scalar(proofs[at + size:at + 2*size]))
                    at += 2*size
                    if kind == _NO_WIDER:
                        if not (1 <= level <= pp.l and gauge.verify_no_wider(pp, self._stmt, leaf[level - 1], level, proof)):
                            return None
                        out.append(Shown("no wider than", level))
                    else:
                        if not gauge.verify_at_least_as_wide(pp, self._stmt, level, proof):
                            return None
                        out.append(Shown("at least as wide as", level))
                elif kind == _ORIGIN:
                    nbytes = (level + 7)//8
                    if not 1 <= level <= pp.l or len(proofs) < at + nbytes + size:
                        return None
                    packed = int.from_bytes(proofs[at:at + nbytes], 'big')
                    if packed >> level:
                        return None
                    bits = tuple(packed >> (level - 1 - i) & 1 for i in range(level))
                    at += nbytes
                    T = suite.curve.decode_scalar(proofs[at:at + size])
                    at += size
                    if not gauge.verify_origin(pp, self._stmt, bits, T):
                        return None
                    out.append(Shown("origin", level, bits))
                else:
                    return None
        except ValueError:
            return None
        return out


@dataclass(frozen=True)
class Match:
    """A delivery that one local membership accepted. `label` is the application's own name for
    that membership. It says nothing about who sent the delivery or who else can read it."""
    label: Hashable
    key: bytes = field(repr=False)
    membership: Membership
    opened: Opened              # checks statements the sender proved about the broadcast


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

    def _scan(self, delivery: bytes, tag: bytes = b"") -> Iterator[Match]:
        self.trials = 0
        try:
            a1, ct, rest = self.suite._open(delivery)
        except Malformed:
            return
        if ct.C0[0].is_identity():
            return                  # (V0) would fail for every credential
        sums: dict[Id, Vec2] = {}
        tried: dict[tuple[bytes, bytes], Opened | None] = {}
        for label, m in self._entries.items():
            ident = (m.issuer_public_key, m.credential)
            if ident not in tried:
                if m.leaf not in sums:
                    sums[m.leaf] = ciphertext_sum(ct, m._sk.y)
                self.trials += 1
                key, _, stmt = self.suite._attempt(m._mpk, m._sk, a1, ct, rest, tag=tag, C_y=sums[m.leaf])
                tried[ident] = None if key is None or stmt is None else Opened(key=key, membership=m, _stmt=stmt)
            opened = tried[ident]
            if opened is not None:
                yield Match(label=label, key=opened.key, membership=m, opened=opened)

    def receive_first(self, delivery: bytes, tag: bytes = b"") -> Match | None:
        """The first local membership, in the order added, that accepts the delivery, or None.
        Stops there: another membership might accept it too (`receive_matches`)."""
        return next(self._scan(delivery, tag), None)

    def receive_matches(self, delivery: bytes, tag: bytes = b"") -> list[Match]:
        """Every local membership that accepts the delivery. Tries them all."""
        return list(self._scan(delivery, tag))
