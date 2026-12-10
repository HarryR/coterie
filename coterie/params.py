# The public parameters pp that every algorithm takes as its first argument.
from __future__ import annotations
from dataclasses import dataclass
from .curve import Curve, G1Point


@dataclass(frozen=True)
class Params:
    curve: Curve        # the pairing e: G1 x G2 -> GT, its generators, sampling and hashing
    l: int              # number of id bits
    H: G1Point          # second base for the bit commitments (2.4): hashed to the curve, so
                        # nobody knows its discrete log and it is unrelated to any issuer's key

    @property
    def n(self) -> int:
        """Length of the key and ciphertext vectors of section 3: the id bits and the constant."""
        return self.l + 1


def params(curve: Curve, l: int) -> Params:
    return Params(curve=curve, l=l, H=curve.hash_to_g1(b"coterie/H"))
