# What the scheme needs from a Type-3 pairing group, and nothing else. Everything in coterie
# is written against these classes, so a backend can be the symbolic model (symbolic.py) or
# a real curve (bn254.py).
#
# Notation follows paper/DRAFTv2.md: G1 and G2 are written additively, with [k]P spelled P*k;
# GT is written multiplicatively.
from __future__ import annotations
from abc import ABC, abstractmethod
from typing import Any, Protocol, Self, Union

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
Element = Union[G1Point, G2Point, GTPoint]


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

    @abstractmethod
    def hash_to_g1(self, tag: bytes) -> G1Point:
        """A point of G1 whose discrete log nobody knows."""

    @abstractmethod
    def hash_to_scalar(self, tag: bytes, *elements: Element | Scalar) -> FieldElement:
        """A random oracle into Z_q^x over points and scalars."""

    @classmethod
    @abstractmethod
    def encode(cls, element: Element | Scalar) -> bytes:
        """Canonical bytes of a point or a scalar. A property of the curve, not of an instance,
        so it is a classmethod: points use it for their own hash and repr."""
