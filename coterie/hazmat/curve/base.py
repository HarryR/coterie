# What the scheme needs from a Type-3 pairing group, and nothing else. Everything in coterie
# is written against these classes, so a backend can be the symbolic model (symbolic.py) or
# a real curve (bn254.py).
#
# Notation follows paper/README.md: G1 and G2 are written additively, with [k]P spelled P*k;
# GT is written multiplicatively.
from __future__ import annotations
from abc import ABC, abstractmethod
from typing import Any, Protocol, Self, Sequence, Union

class FieldElement(Protocol):
    """An element of Z_q that is not a plain int: a sympy expression in the symbolic model, a
    field-element class on a real curve. It mixes with ints on either side."""
    def __add__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __radd__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __sub__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __rsub__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __mul__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __rmul__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __truediv__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __rtruediv__(self, other: FieldElement | int, /) -> FieldElement: ...
    def __neg__(self) -> FieldElement: ...

# An element of Z_q as scheme code handles it: a field element, or a small int such as a bit,
# a coefficient 1 - 2*b, or a count. Sampling and hashing always give a FieldElement, which is
# what makes 1/phi and z/rho well-typed: int / int would be a float.
Scalar = Union[FieldElement, int]


class Point(ABC):
    """An element of G1 or G2."""

    @abstractmethod
    def __add__(self, other: Self, /) -> Self: ...

    @abstractmethod
    def __sub__(self, other: Self, /) -> Self: ...

    @abstractmethod
    def __neg__(self) -> Self: ...

    @abstractmethod
    def __mul__(self, k: Scalar, /) -> Self:
        """[k]P"""

    @abstractmethod
    def is_identity(self) -> bool: ...


class G1Point(Point):
    pass


class G2Point(Point):
    pass


class GTPoint(ABC):
    """An element of GT."""

    @abstractmethod
    def __mul__(self, other: Self, /) -> Self: ...

    @abstractmethod
    def __truediv__(self, other: Self, /) -> Self: ...

    @abstractmethod
    def __pow__(self, k: Scalar, /) -> Self: ...

    @abstractmethod
    def is_identity(self) -> bool: ...


# Anything a curve can encode or hash besides a scalar
Element = Union[Point, GTPoint]


class Curve(ABC):
    """A Type-3 pairing e: G1 x G2 -> GT of prime order q, with what the scheme needs around it."""

    name: str
    G1: G1Point             # the generator G_1
    G2: G2Point             # the generator G_2

    @abstractmethod
    def random_scalar(self, hint: str = 's', nonzero: bool = False) -> FieldElement:
        """Uniform in Z_q, or in Z_q^x. `hint` names the symbol in the symbolic model."""

    @abstractmethod
    def is_zero(self, s: Scalar) -> bool: ...

    @abstractmethod
    def pairing(self, P: G1Point, Q: G2Point) -> GTPoint: ...

    def pairing_product(self, terms: Sequence[tuple[G1Point, G2Point]]) -> GTPoint:
        """prod_i e(L_i, R_i), for at least one term. The value is what multiplying the
        pairings gives; a backend overrides this to run one Miller loop per term and a single
        final exponentiation."""
        out = self.pairing(*terms[0])
        for L, R in terms[1:]:
            out = out * self.pairing(L, R)
        return out

    def pairing_check(self, terms: Sequence[tuple[G1Point, G2Point]]) -> bool:
        """The pairing-product check of the draft's notation: prod_i e(L_i, R_i) = 1. Every
        pairing equation an algorithm tests goes through here; no two elements of G_T are
        compared."""
        return self.pairing_product(terms).is_identity()

    @abstractmethod
    def hash_to_g1(self, label: bytes) -> G1Point:
        """A point of G1 whose discrete log nobody knows."""

    @abstractmethod
    def hash_to_scalar(self, label: bytes, *parts: Element | Scalar | bytes, nonzero: bool = True) -> FieldElement:
        """A random oracle over an ordered list of points, scalars and byte strings, into
        Z_q^x, or into all of Z_q when `nonzero` is False. A point or scalar is hashed as its
        encoding, so passing the encoding instead gives the same value. The two ranges are
        separate oracles."""

    @classmethod
    @abstractmethod
    def encode(cls, element: Element | Scalar) -> bytes:
        """Canonical bytes of a point or a scalar. A property of the curve, not of an instance,
        so it is a classmethod: points use it for their own hash and repr."""


class WireCurve(Curve):
    """A curve whose points and scalars have a byte encoding that can be read back. Decoding is
    where untrusted input enters, so it validates: the right length, the canonical encoding of
    a point that is on the curve and in the group of order q, or of a scalar below q. Each
    `decode_*` raises ValueError otherwise. The symbolic model is not a WireCurve."""

    G1_BYTES: int
    G2_BYTES: int
    SCALAR_BYTES: int

    @classmethod
    @abstractmethod
    def decode_g1(cls, data: bytes) -> G1Point: ...

    @classmethod
    @abstractmethod
    def decode_g2(cls, data: bytes) -> G2Point: ...

    @classmethod
    @abstractmethod
    def decode_scalar(cls, data: bytes) -> FieldElement: ...
