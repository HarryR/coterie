# BN254 (alt_bn128) behind the interface of base.py, on py_ecc.
#
# Real points and real pairings, so the algebra of the scheme is exercised on a real curve and
# sizes can be measured. It does not make the scheme secure: see coterie/__init__.py.
# py_ecc is pure Python: a pairing is about a quarter of a second.
#
# Encodings are compressed, 32 bytes for G1 and 64 for G2, as counted in the draft (6.9).
#
# py_ecc is the outlier among BN254 libraries in how it holds an element of G_T, in two ways
# (draft section 8, experiments/gt_encoding.py). `encode` puts a G_T element into the form
# arkworks and mcl produce natively, which is the canonical one for this curve:
#   - the tower basis, where py_ecc has one degree-12 extension
#   - the pairing raised to c = 2z(6z^2 + 3z + 1), where py_ecc has the exact reduced pairing
from __future__ import annotations
import hashlib
import secrets
from typing import Generic, Self, TypeVar
from py_ecc import optimized_bn128 as bn
from py_ecc.fields import optimized_bn128_FQ as FQ, optimized_bn128_FQ2 as FQ2, optimized_bn128_FQ12 as FQ12
from .base import Curve, Element, G1Point, G2Point, GTPoint, Scalar

F = TypeVar('F', FQ, FQ2)       # the field a point's coordinates are in

z: int = 4965661367192848881    # the BN parameter: p and q are polynomials in it
# The fast final exponentiation (Fuentes-Castaneda, Knapp, Rodriguez-Henriquez) computes the
# reduced pairing to this power. Product checks cannot see it; anything hashed from G_T can.
GT_MULTIPLE: int = 2*z*(6*z**2 + 3*z + 1)

def gt_tower(v: FQ12) -> tuple[int, ...]:
    """The coefficients of an F_p^12 element in the tower
        F_p^2 = F_p[u]/(u^2 + 1),  F_p^6 = F_p^2[v]/(v^3 - (9 + u)),  F_p^12 = F_p^6[w]/(w^2 - v)
    from py_ecc's F_p[w]/(w^12 - 18 w^6 + 82). There w^6 = 9 + u, so w^(i+6) = w^i (9 + u), and
    w^i = v^j w^k for i = 2j + k < 6. Ordered as arkworks serialises an Fq12: for the w-power k
    in (0, 1), for the v-power j in (0, 1, 2), the F_p^2 coefficient as (real, imaginary)."""
    a = [int(c) for c in v.coeffs]
    out: list[int] = []
    for k in (0, 1):
        for j in (0, 1, 2):
            i = 2*j + k
            out += [(a[i] + 9*a[i + 6]) % p, a[i + 6]]
    return tuple(out)

q: int = bn.curve_order         # the order of G1, G2 and GT
p: int = bn.field_modulus       # the base field; plays no part in the scheme


class Fr:
    """An element of Z_q. Mixes with plain ints on either side."""
    __slots__ = ('n',)

    def __init__(self, n: int | Fr) -> None:
        self.n: int = (n.n if isinstance(n, Fr) else n) % q     # n mod q

    @staticmethod
    def _int(other: Scalar) -> int:
        if isinstance(other, Fr):
            return other.n
        if isinstance(other, int):
            return other % q
        raise TypeError(f"not a scalar: {other!r}")

    def __int__(self) -> int: return self.n
    def __index__(self) -> int: return self.n
    def __repr__(self) -> str: return f"Fr({self.n})"
    def __hash__(self) -> int: return hash(self.n)
    def __eq__(self, other: object) -> bool:
        return isinstance(other, (Fr, int)) and self.n == Fr._int(other)

    def __add__(self, other: Scalar) -> Fr: return Fr(self.n + Fr._int(other))
    def __sub__(self, other: Scalar) -> Fr: return Fr(self.n - Fr._int(other))
    def __mul__(self, other: Scalar) -> Fr: return Fr(self.n * Fr._int(other))
    def __neg__(self) -> Fr: return Fr(-self.n)
    def __radd__(self, other: Scalar) -> Fr: return Fr(Fr._int(other) + self.n)
    def __rsub__(self, other: Scalar) -> Fr: return Fr(Fr._int(other) - self.n)
    def __rmul__(self, other: Scalar) -> Fr: return Fr(Fr._int(other) * self.n)

    def inverse(self) -> Fr:
        if self.n == 0:
            raise ZeroDivisionError("0 has no inverse in Z_q")
        return Fr(pow(self.n, -1, q))

    def __truediv__(self, other: Scalar) -> Fr: return self * Fr(Fr._int(other)).inverse()
    def __rtruediv__(self, other: Scalar) -> Fr: return Fr(Fr._int(other)) * self.inverse()
    def __pow__(self, k: int) -> Fr: return Fr(pow(self.n, k, q))


def _scalar(k: Scalar) -> int:
    return Fr._int(k)


class _Point(Generic[F]):
    """A point in projective coordinates, as py_ecc keeps them."""
    __slots__ = ('pt',)

    def __init__(self, pt: tuple[F, F, F]) -> None:
        self.pt = pt

    def __add__(self, other: Self) -> Self:
        if type(other) is not type(self):
            raise TypeError(f"cannot add {type(other).__name__} to {type(self).__name__}")
        return type(self)(bn.add(self.pt, other.pt))

    def __neg__(self) -> Self:
        return type(self)(bn.neg(self.pt))

    def __sub__(self, other: Self) -> Self:
        return self + (-other)

    def __mul__(self, k: Scalar) -> Self:
        return type(self)(bn.multiply(self.pt, _scalar(k)))

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _Point) and type(other) is type(self) and bn.eq(self.pt, other.pt)

    def is_identity(self) -> bool:
        return bn.is_inf(self.pt)


class G1(_Point[FQ], G1Point):
    def __hash__(self) -> int: return hash(BN254.encode(self))
    def __repr__(self) -> str: return f"G1({BN254.encode(self).hex()})"

class G2(_Point[FQ2], G2Point):
    def __hash__(self) -> int: return hash(BN254.encode(self))
    def __repr__(self) -> str: return f"G2({BN254.encode(self).hex()})"

class GT(GTPoint):
    __slots__ = ('v',)

    def __init__(self, v: FQ12) -> None:
        self.v = v

    def __mul__(self, other: Self) -> Self: return type(self)(self.v * other.v)
    def __truediv__(self, other: Self) -> Self: return type(self)(self.v / other.v)
    def __pow__(self, k: Scalar) -> Self: return type(self)(self.v ** _scalar(k))
    def __eq__(self, other: object) -> bool: return isinstance(other, GT) and self.v == other.v
    def __hash__(self) -> int: return hash(BN254.encode(self))
    def __repr__(self) -> str: return f"GT({BN254.encode(self)[:8].hex()}...)"
    def is_identity(self) -> bool: return self.v == FQ12.one()


class BN254(Curve):
    name = "bn254"

    def __init__(self) -> None:
        self.G1 = G1(bn.G1)
        self.G2 = G2(bn.G2)
        self._bases: dict[bytes, G1] = {}

    def random_scalar(self, hint: str = 's', nonzero: bool = False) -> Fr:
        return Fr(1 + secrets.randbelow(q - 1) if nonzero else secrets.randbelow(q))

    def is_zero(self, s: Scalar) -> bool:
        return _scalar(s) == 0

    def pairing(self, P: G1Point, Q: G2Point) -> GT:
        assert isinstance(P, G1) and isinstance(Q, G2)
        if P.is_identity() or Q.is_identity():
            return GT(FQ12.one())
        return GT(bn.pairing(Q.pt, P.pt))               # py_ecc takes the G2 point first

    def hash_to_g1(self, tag: bytes) -> G1:
        """Try-and-increment: hash to an x, keep the first that is on y^2 = x^3 + 3. G1 has
        cofactor 1, so every point of the curve is in the group. Not constant time, which
        does not matter for a public parameter."""
        if tag not in self._bases:
            counter = 0
            while True:
                h = hashlib.sha512(b"coterie/hash_to_g1" + len(tag).to_bytes(2, 'big') + tag + counter.to_bytes(4, 'big')).digest()
                x = int.from_bytes(h[:48], 'big') % p
                rhs = (x*x*x + 3) % p
                y = pow(rhs, (p + 1)//4, p)             # p = 3 mod 4
                if y*y % p == rhs:
                    if (h[63] & 1) != (y & 1):
                        y = p - y
                    self._bases[tag] = G1((bn.FQ(x), bn.FQ(y), bn.FQ(1)))
                    break
                counter += 1
        return self._bases[tag]

    def hash_to_scalar(self, tag: bytes, *elements: Element | Scalar) -> Fr:
        h = hashlib.sha512(b"coterie/hash_to_scalar" + len(tag).to_bytes(2, 'big') + tag)
        for element in elements:
            data = self.encode(element)
            h.update(len(data).to_bytes(4, 'big') + data)
        return Fr(1 + int.from_bytes(h.digest(), 'big') % (q - 1))      # into Z_q^x

    # G1: the x coordinate in 32 bytes. p is 254 bits, so the top two bits are free: 0x80 marks the
    # identity, 0x40 the parity of y.
    # G2: x = x0 + x1*i as x1 || x0, 64 bytes, with the same two flags; the y flag says whether y is
    # the larger of y and -y, comparing (y1, y0).
    # GT: the canonical form of draft section 8, 384 bytes: the element raised to GT_MULTIPLE,
    # its twelve tower coefficients, each 32 bytes little-endian. That is how arkworks
    # serialises the Fq12 its own pairing returns.
    # Scalars: 32 bytes.
    @classmethod
    def encode(cls, element: Element | Scalar) -> bytes:
        if isinstance(element, G1):
            if element.is_identity():
                return bytes([0x80]) + bytes(31)
            x, y = bn.normalize(element.pt)
            out = bytearray(int(x).to_bytes(32, 'big'))
            out[0] |= 0x40 if int(y) & 1 else 0
            return bytes(out)
        if isinstance(element, G2):
            if element.is_identity():
                return bytes([0x80]) + bytes(63)
            x, y = bn.normalize(element.pt)
            x0, x1 = (int(c) for c in x.coeffs)
            y0, y1 = (int(c) for c in y.coeffs)
            out = bytearray(x1.to_bytes(32, 'big') + x0.to_bytes(32, 'big'))
            out[0] |= 0x40 if (y1, y0) > ((p - y1) % p, (p - y0) % p) else 0
            return bytes(out)
        if isinstance(element, GT):
            return b"".join(c.to_bytes(32, 'little') for c in gt_tower(element.v ** GT_MULTIPLE))
        if isinstance(element, (G1Point, G2Point, GTPoint)):
            raise TypeError(f"a point of another curve: {element!r}")
        return _scalar(element).to_bytes(32, 'big')
