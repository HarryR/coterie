# The public parameters pp that every algorithm takes as its first argument.
from __future__ import annotations
from dataclasses import dataclass
from .curve import Curve, G1Point


VERSION = b"v0"         # v0: nothing about the encodings or the proof is stable yet


def suite_id(curve: Curve, l: int, policy: bytes = b"subtree") -> bytes:
    """The name of one instantiation: scheme version, curve, policy and id length, for example
    b"coterie/v0/bn254/subtree/l=16". Every hash in the scheme is domain-separated by it, so
    values made under one suite mean nothing under another."""
    return b"/".join([b"coterie", VERSION, curve.name.encode(), policy, b"l=%d" % l])


@dataclass(frozen=True)
class Params:
    curve: Curve        # the pairing e: G1 x G2 -> GT, its generators, sampling and hashing
    l: int              # number of id bits
    suite: bytes        # suite_id(curve, l): the prefix of every domain-separation label
    H: G1Point          # second base for the bit commitments (2.4): hashed to the curve, so
                        # nobody knows its discrete log and it is unrelated to any issuer's key

    @property
    def n(self) -> int:
        """Length of the key and ciphertext vectors of section 3: the id bits and the constant."""
        return self.l + 1


    def label(self, name: bytes) -> bytes:
        """The domain-separation label for one use of a hash under this suite."""
        return self.suite + b"/" + name


def params(curve: Curve, l: int) -> Params:
    suite = suite_id(curve, l)
    return Params(curve=curve, l=l, suite=suite, H=curve.hash_to_g1(suite + b"/H"))
