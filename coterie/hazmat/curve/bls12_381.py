# BLS12-381 behind the interface of base.py, on py_ecc.
#
# Real points and real pairings; it does not make the scheme secure (coterie/__init__.py).
#
# Encodings of G1 and G2 are the compressed ones everyone uses for this curve (the "ZCash"
# format): 48 and 96 bytes. The base H is hashed to G1 as in RFC 9380.
#
# For G_T py_ecc is again the outlier (experiments/gt_encoding.py). arkworks and mcl return the
# same 576 bytes for e(G1, G2); py_ecc differs from them in two ways, and `encode` converts:
#   - the tower basis, where py_ecc has one degree-12 extension
#   - the value: theirs is py_ecc's raised to -3. The 3 is their final exponentiation, which
#     computes a multiple of the exact exponent; the sign is py_ecc returning the inverse
from __future__ import annotations
import hashlib
from typing import Generic, Self, Sequence, TypeVar
from py_ecc import optimized_bls12_381 as bls
from py_ecc.bls.hash_to_curve import hash_to_G1
from py_ecc.bls.point_compression import compress_G1, compress_G2, decompress_G1, decompress_G2
from py_ecc.bls.typing import G1Compressed, G2Compressed
from py_ecc.fields import optimized_bls12_381_FQ as FQ, optimized_bls12_381_FQ2 as FQ2, optimized_bls12_381_FQ12 as FQ12
from . import _py_ecc
from .base import Element, G1Point, G2Point, GTPoint, Point, Scalar

F = TypeVar('F', FQ, FQ2)       # the field a point's coordinates are in

q: int = bls.curve_order        # the order of G1, G2 and GT
p: int = bls.field_modulus      # the base field; plays no part in the scheme
x: int = -0xd201000000010000    # the BLS parameter: p and q are polynomials in it

# The canonical G_T value is py_ecc's raised to this (see the header)
GT_MULTIPLE: int = -3

def gt_tower(v: _py_ecc.FQ12) -> tuple[int, ...]:
    """The coefficients of an F_p^12 element in the tower
        F_p^2 = F_p[u]/(u^2 + 1),  F_p^6 = F_p^2[v]/(v^3 - (1 + u)),  F_p^12 = F_p^6[w]/(w^2 - v)
    from py_ecc's F_p[w]/(w^12 - 2 w^6 + 2). There w^6 = 1 + u, so w^(i+6) = w^i (1 + u), and
    w^i = v^j w^k for i = 2j + k < 6. Ordered as arkworks serialises an Fq12: for the w-power k
    in (0, 1), for the v-power j in (0, 1, 2), the F_p^2 coefficient as (real, imaginary)."""
    a = [int(c) for c in v.coeffs]
    out: list[int] = []
    for k in (0, 1):
        for j in (0, 1, 2):
            i = 2*j + k
            out += [(a[i] + a[i + 6]) % p, a[i + 6]]
    return tuple(out)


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
        return type(self)(bls.add(self.pt, other.pt))

    def __neg__(self) -> Self:
        return type(self)(bls.neg(self.pt))

    def __sub__(self, other: Self) -> Self:
        return self + (-other)

    def __mul__(self, k: Scalar) -> Self:
        return type(self)(bls.multiply(self.pt, Fr.to_int(k)))

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _Point) and type(other) is type(self) and bls.eq(self.pt, other.pt)

    def is_identity(self) -> bool:
        return bls.is_inf(self.pt)


class G1(_Point[FQ], G1Point):
    def __hash__(self) -> int: return hash(BLS12_381.encode(self))
    def __repr__(self) -> str: return f"G1({BLS12_381.encode(self).hex()})"

class G2(_Point[FQ2], G2Point):
    def __hash__(self) -> int: return hash(BLS12_381.encode(self))
    def __repr__(self) -> str: return f"G2({BLS12_381.encode(self).hex()})"

class GT(_py_ecc.GT):
    fr = Fr
    __slots__ = ()

    def __hash__(self) -> int: return hash(BLS12_381.encode(self))
    def __repr__(self) -> str: return f"GT({BLS12_381.encode(self)[:8].hex()}...)"


class BLS12_381(_py_ecc.PyEccCurve):
    name = "bls12-381"
    Fr = Fr

    G1_BYTES = 48
    G2_BYTES = 96

    def __init__(self, seed: bytes | None = None) -> None:
        super().__init__(seed)
        self.G1 = G1(bls.G1)
        self.G2 = G2(bls.G2)
        self._bases: dict[bytes, G1] = {}

    @classmethod
    def decode_g1(cls, data: bytes) -> G1:
        """The standard compressed encoding, read back, with the check that the point has
        order q: both curves have a cofactor here."""
        if len(data) != cls.G1_BYTES:
            raise ValueError("a G1 point is 48 bytes")
        point = G1(decompress_G1(G1Compressed(int.from_bytes(data, 'big'))))    # raises ValueError
        if not bls.is_inf(bls.multiply(point.pt, q)):
            raise ValueError("not in the group of order q")
        if cls.encode(point) != data:
            raise ValueError("not the canonical encoding")
        return point

    @classmethod
    def decode_g2(cls, data: bytes) -> G2:
        if len(data) != cls.G2_BYTES:
            raise ValueError("a G2 point is 96 bytes")
        z = G2Compressed((int.from_bytes(data[:48], 'big'), int.from_bytes(data[48:], 'big')))
        point = G2(decompress_G2(z))                                            # raises ValueError
        if not bls.is_inf(bls.multiply(point.pt, q)):
            raise ValueError("not in the group of order q")
        if cls.encode(point) != data:
            raise ValueError("not the canonical encoding")
        return point

    def pairing(self, P: G1Point, Q: G2Point) -> GT:
        assert isinstance(P, G1) and isinstance(Q, G2)
        if P.is_identity() or Q.is_identity():
            return GT(FQ12.one())
        return GT(bls.pairing(Q.pt, P.pt))              # py_ecc takes the G2 point first

    def pairing_product(self, terms: Sequence[tuple[G1Point, G2Point]]) -> GT:
        """One Miller loop per term and one final exponentiation."""
        f = FQ12.one()
        for P, Q in terms:
            assert isinstance(P, G1) and isinstance(Q, G2)
            if not (P.is_identity() or Q.is_identity()):
                f = f * bls.pairing(Q.pt, P.pt, final_exponentiate=False)
        return GT(bls.final_exponentiate(f))

    def hash_to_g1(self, label: bytes) -> G1:
        """RFC 9380 hash to G1 (simplified SWU, SHA-256), which also clears the cofactor."""
        if label not in self._bases:
            # py_ecc annotates the third argument as a hash object; it takes the constructor
            self._bases[label] = G1(hash_to_G1(label, b"coterie/bls12-381/hash_to_g1", hashlib.sha256))    # type: ignore[arg-type]
        return self._bases[label]

    # G1 and G2: the compressed encoding standard for this curve, 48 and 96 bytes.
    # GT: the canonical form, 576 bytes: the element raised to GT_MULTIPLE, its twelve tower
    # coefficients, each 48 bytes little-endian. Byte for byte what arkworks and mcl return.
    # Scalars: 32 bytes, least significant byte first, as arkworks serialises them. (The point
    # encodings above are the curve's standard ones, which are big-endian.)
    @classmethod
    def encode(cls, element: Element | Scalar) -> bytes:
        if isinstance(element, G1):
            return compress_G1(element.pt).to_bytes(48, 'big')
        if isinstance(element, G2):
            z1, z2 = compress_G2(element.pt)
            return z1.to_bytes(48, 'big') + z2.to_bytes(48, 'big')
        if isinstance(element, GT):
            return b"".join(c.to_bytes(48, 'little') for c in gt_tower(element.v.inv() ** -GT_MULTIPLE))
        if isinstance(element, (Point, GTPoint)):
            raise TypeError(f"a point of another curve: {element!r}")
        return Fr.to_int(element).to_bytes(32, 'little')
