# What the py_ecc-backed curves (bn254.py, bls12_381.py) share: the scalar field, the G_T
# wrapper, and sampling and hashing to a scalar. Each curve module supplies its own points,
# pairing, hash to G1 and encodings, because those are where curves differ.
from __future__ import annotations
import hashlib
import secrets
from typing import ClassVar, Self
from py_ecc.fields.optimized_field_elements import FQ12
from .base import Element, GTPoint, Scalar, WireCurve


class Fr:
    """An element of Z_q, for the q of one curve. Mixes with plain ints on either side."""
    q: ClassVar[int]
    __slots__ = ('n',)

    def __init__(self, n: int | Fr) -> None:
        self.n: int = self.to_int(n)

    @classmethod
    def to_int(cls, other: Scalar) -> int:
        if isinstance(other, Fr):
            if other.q != cls.q:
                raise TypeError(f"a scalar of another curve: {other!r}")
            return other.n
        if isinstance(other, int):
            return other % cls.q
        raise TypeError(f"not a scalar: {other!r}")

    def __int__(self) -> int: return self.n
    def __index__(self) -> int: return self.n
    def __repr__(self) -> str: return f"Fr({self.n})"
    def __hash__(self) -> int: return hash(self.n)
    def __eq__(self, other: object) -> bool:
        return isinstance(other, (Fr, int)) and self.n == self.to_int(other)

    def __add__(self, other: Scalar) -> Self: return type(self)(self.n + self.to_int(other))
    def __sub__(self, other: Scalar) -> Self: return type(self)(self.n - self.to_int(other))
    def __mul__(self, other: Scalar) -> Self: return type(self)(self.n * self.to_int(other))
    def __neg__(self) -> Self: return type(self)(-self.n)
    def __radd__(self, other: Scalar) -> Self: return type(self)(self.to_int(other) + self.n)
    def __rsub__(self, other: Scalar) -> Self: return type(self)(self.to_int(other) - self.n)
    def __rmul__(self, other: Scalar) -> Self: return type(self)(self.to_int(other) * self.n)

    def inverse(self) -> Self:
        if self.n == 0:
            raise ZeroDivisionError("0 has no inverse in Z_q")
        return type(self)(pow(self.n, -1, self.q))

    def __truediv__(self, other: Scalar) -> Self: return self * type(self)(self.to_int(other)).inverse()
    def __rtruediv__(self, other: Scalar) -> Self: return type(self)(self.to_int(other)) * self.inverse()
    def __pow__(self, k: int) -> Self: return type(self)(pow(self.n, k, self.q))


class GT(GTPoint):
    """An element of G_T as py_ecc holds it: in ITS basis, and as the value ITS pairing returns.
    Neither is the canonical form; the curve's `encode` converts (draft section 8)."""
    fr: ClassVar[type[Fr]]
    __slots__ = ('v',)

    def __init__(self, v: FQ12) -> None:
        self.v = v

    def __mul__(self, other: Self) -> Self: return type(self)(self.v * other.v)
    def __truediv__(self, other: Self) -> Self: return type(self)(self.v / other.v)
    def __pow__(self, k: Scalar) -> Self: return type(self)(self.v ** self.fr.to_int(k))
    def __eq__(self, other: object) -> bool: return isinstance(other, GT) and type(other) is type(self) and self.v == other.v
    def is_identity(self) -> bool: return self.v == type(self.v).one()


class PyEccCurve(WireCurve):
    """Sampling, hashing to a scalar and scalar decoding, the same on every py_ecc curve."""
    Fr: ClassVar[type[Fr]]
    SCALAR_BYTES = 32

    def __init__(self, seed: bytes | None = None) -> None:
        """With a seed, every "random" scalar comes from SHAKE-256 of the seed and a counter:
        reproducible, for test vectors, and never for anything else."""
        self._seed = seed
        self._drawn = 0

    def _uniform(self, bound: int) -> int:
        """Uniform in [0, bound)"""
        if self._seed is None:
            return secrets.randbelow(bound)
        self._drawn += 1
        stream = hashlib.shake_256(b"coterie/test-vector-randomness" + len(self._seed).to_bytes(2, 'little')
                                   + self._seed + self._drawn.to_bytes(8, 'little')).digest(64)
        return int.from_bytes(stream, 'little') % bound

    def random_scalar(self, hint: str = 's', nonzero: bool = False) -> Fr:
        q = self.Fr.q
        return self.Fr(1 + self._uniform(q - 1) if nonzero else self._uniform(q))

    @classmethod
    def decode_scalar(cls, data: bytes) -> Fr:
        if len(data) != cls.SCALAR_BYTES:
            raise ValueError("a scalar is 32 bytes")
        n = int.from_bytes(data, 'little')
        if n >= cls.Fr.q:
            raise ValueError("a scalar is below the group order")
        return cls.Fr(n)

    def is_zero(self, s: Scalar) -> bool:
        return self.Fr.to_int(s) == 0

    def hash_to_scalar(self, label: bytes, *parts: Element | Scalar | bytes, nonzero: bool = True) -> Fr:
        # Injective in (range, label, the ordered parts): every field is length-prefixed and the
        # number of parts is included
        domain = b"/hash_to_nonzero_scalar" if nonzero else b"/hash_to_scalar"
        h = hashlib.sha512(b"coterie/" + self.name.encode() + domain + len(label).to_bytes(2, 'little') + label
                           + len(parts).to_bytes(4, 'little'))
        for part in parts:
            data = part if isinstance(part, bytes) else self.encode(part)
            h.update(len(data).to_bytes(4, 'little') + data)
        n = int.from_bytes(h.digest(), 'little')        # 512 bits, so the reduction is close to uniform
        return self.Fr(1 + n % (self.Fr.q - 1) if nonzero else n % self.Fr.q)
