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
from typing import Generic, Self, Sequence, TypeVar
from py_ecc import optimized_bn128 as bn
from py_ecc.fields import optimized_bn128_FQ as FQ, optimized_bn128_FQ2 as FQ2, optimized_bn128_FQ12 as FQ12
from . import _py_ecc
from .base import Element, G1Point, G2Point, GTPoint, Point, Scalar

F = TypeVar('F', FQ, FQ2)       # the field a point's coordinates are in

z: int = 4965661367192848881    # the BN parameter: p and q are polynomials in it
# The fast final exponentiation (Fuentes-Castaneda, Knapp, Rodriguez-Henriquez) computes the
# reduced pairing to this power. Product checks cannot see it; anything hashed from G_T can.
GT_MULTIPLE: int = 2*z*(6*z**2 + 3*z + 1)

def _fq2_sqrt(a0: int, a1: int) -> tuple[int, int] | None:
    """A square root of a0 + a1 i in F_p^2 = F_p[i]/(i^2 + 1), for p = 3 mod 4, or None.
    With (x0 + x1 i)^2 = a: x0^2 - x1^2 = a0 and 2 x0 x1 = a1, so x0^2 = (a0 + n)/2 for a square
    root n of the norm a0^2 + a1^2."""
    def sqrt(v: int) -> int | None:
        r = pow(v, (p + 1)//4, p)
        return r if r*r % p == v % p else None
    if a1 == 0:
        r = sqrt(a0)
        if r is not None:
            return (r, 0)
        r = sqrt(-a0 % p)                                   # a0 = -(r^2) = (r i)^2
        return None if r is None else (0, r)
    n = sqrt((a0*a0 + a1*a1) % p)
    if n is None:
        return None
    half = pow(2, -1, p)
    x0 = sqrt((a0 + n)*half % p)
    if x0 is None:
        x0 = sqrt((a0 - n)*half % p)
    if x0 is None or x0 == 0:
        return None
    x1 = a1*pow(2*x0, -1, p) % p
    if ((x0*x0 - x1*x1) % p, 2*x0*x1 % p) != (a0 % p, a1 % p):
        return None
    return (x0, x1)

def gt_tower(v: _py_ecc.FQ12) -> tuple[int, ...]:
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


class Fr(_py_ecc.Fr):
    q = q
    __slots__ = ()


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
        return type(self)(bn.multiply(self.pt, Fr.to_int(k)))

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

class GT(_py_ecc.GT):
    fr = Fr
    __slots__ = ()

    def __hash__(self) -> int: return hash(BN254.encode(self))
    def __repr__(self) -> str: return f"GT({BN254.encode(self)[:8].hex()}...)"


class BN254(_py_ecc.PyEccCurve):
    name = "bn254"
    Fr = Fr

    G1_BYTES = 32
    G2_BYTES = 64

    def __init__(self, seed: bytes | None = None) -> None:
        super().__init__(seed)
        self.G1 = G1(bn.G1)
        self.G2 = G2(bn.G2)
        self._bases: dict[bytes, G1] = {}

    @classmethod
    def decode_g1(cls, data: bytes) -> G1:
        """The inverse of `encode` on G1. The curve has cofactor 1, so a point on it is in the group."""
        if len(data) != cls.G1_BYTES:
            raise ValueError("a G1 point is 32 bytes")
        if data[31] & 0x40:
            point = G1(bn.Z1)
        else:
            x = int.from_bytes(data[:31] + bytes([data[31] & 0x3f]), 'little')
            if x >= p:
                raise ValueError("x is not below the field modulus")
            rhs = (x*x*x + 3) % p
            y = pow(rhs, (p + 1)//4, p)                     # p = 3 mod 4
            if y*y % p != rhs:
                raise ValueError("not on the curve")
            if (y > p - y) != bool(data[31] & 0x80):
                y = p - y
            point = G1((FQ(x), FQ(y), FQ(1)))
        if cls.encode(point) != data:
            raise ValueError("not the canonical encoding")
        return point

    @classmethod
    def decode_g2(cls, data: bytes) -> G2:
        """The inverse of `encode` on G2, with the check that the point has order q: the twist
        has a large cofactor, so being on it is not enough."""
        if len(data) != cls.G2_BYTES:
            raise ValueError("a G2 point is 64 bytes")
        if data[63] & 0x40:
            point = G2(bn.Z2)
        else:
            x0 = int.from_bytes(data[:32], 'little')
            x1 = int.from_bytes(data[32:63] + bytes([data[63] & 0x3f]), 'little')
            if x0 >= p or x1 >= p:
                raise ValueError("x is not below the field modulus")
            x = FQ2([x0, x1])
            rhs = x*x*x + bn.b2
            root = _fq2_sqrt(int(rhs.coeffs[0]), int(rhs.coeffs[1]))
            if root is None:
                raise ValueError("not on the curve")
            y0, y1 = root
            larger = (y1, y0) > ((p - y1) % p, (p - y0) % p)
            if larger != bool(data[63] & 0x80):
                y0, y1 = (p - y0) % p, (p - y1) % p
            point = G2((x, FQ2([y0, y1]), FQ2.one()))
            if not bn.is_inf(bn.multiply(point.pt, q)):
                raise ValueError("not in the group of order q")
        if cls.encode(point) != data:
            raise ValueError("not the canonical encoding")
        return point

    def pairing(self, P: G1Point, Q: G2Point) -> GT:
        assert isinstance(P, G1) and isinstance(Q, G2)
        if P.is_identity() or Q.is_identity():
            return GT(FQ12.one())
        return GT(bn.pairing(Q.pt, P.pt))               # py_ecc takes the G2 point first

    def pairing_product(self, terms: Sequence[tuple[G1Point, G2Point]]) -> GT:
        """One Miller loop per term and one final exponentiation."""
        f = FQ12.one()
        for P, Q in terms:
            assert isinstance(P, G1) and isinstance(Q, G2)
            if not (P.is_identity() or Q.is_identity()):
                f = f * bn.pairing(Q.pt, P.pt, final_exponentiate=False)
        return GT(bn.final_exponentiate(f))

    def hash_to_g1(self, label: bytes) -> G1:
        """Try-and-increment: hash to an x, keep the first that is on y^2 = x^3 + 3. G1 has
        cofactor 1, so every point of the curve is in the group. Not constant time, which
        does not matter for a public parameter."""
        if label not in self._bases:
            counter = 0
            while True:
                h = hashlib.sha512(b"coterie/bn254/hash_to_g1" + len(label).to_bytes(2, 'little') + label + counter.to_bytes(4, 'little')).digest()
                x = int.from_bytes(h[:48], 'little') % p
                rhs = (x*x*x + 3) % p
                y = pow(rhs, (p + 1)//4, p)             # p = 3 mod 4
                if y*y % p == rhs:
                    if (h[63] & 1) != (y & 1):
                        y = p - y
                    self._bases[label] = G1((bn.FQ(x), bn.FQ(y), bn.FQ(1)))
                    break
                counter += 1
        return self._bases[label]

    # G1 and G2: arkworks' compressed form (ark-serialize), checked against ark-bn254 itself by
    # `make experiments-arkworks`. There is no standard compressed form for this curve; this one is canonical
    # for the suite.
    # G1: the x coordinate in 32 bytes, least significant byte first. p is 254 bits, so the top
    # two bits of the last byte are free: 0x80 says y is the larger of y and -y, 0x40 marks the
    # identity (all other bits zero).
    # G2: x = x0 + x1*i as x0 || x1, each 32 bytes least significant byte first, 64 bytes, with
    # the same two flags in the last byte; "larger" compares (y1, y0).
    # GT: the canonical form of draft section 8, 384 bytes: the element raised to GT_MULTIPLE,
    # its twelve tower coefficients, each 32 bytes little-endian. That is how arkworks
    # serialises the Fq12 its own pairing returns.
    # Scalars: 32 bytes, least significant byte first, as arkworks serialises them.
    @classmethod
    def encode(cls, element: Element | Scalar) -> bytes:
        if isinstance(element, G1):
            if element.is_identity():
                return bytes(31) + bytes([0x40])
            x, y = bn.normalize(element.pt)
            out = bytearray(int(x).to_bytes(32, 'little'))
            out[31] |= 0x80 if int(y) > p - int(y) else 0
            return bytes(out)
        if isinstance(element, G2):
            if element.is_identity():
                return bytes(63) + bytes([0x40])
            x, y = bn.normalize(element.pt)
            x0, x1 = (int(c) for c in x.coeffs)
            y0, y1 = (int(c) for c in y.coeffs)
            out = bytearray(x0.to_bytes(32, 'little') + x1.to_bytes(32, 'little'))
            out[63] |= 0x80 if (y1, y0) > ((p - y1) % p, (p - y0) % p) else 0
            return bytes(out)
        if isinstance(element, GT):
            return b"".join(c.to_bytes(32, 'little') for c in gt_tower(element.v ** GT_MULTIPLE))
        if isinstance(element, (Point, GTPoint)):
            raise TypeError(f"a point of another curve: {element!r}")
        return Fr.to_int(element).to_bytes(32, 'little')
