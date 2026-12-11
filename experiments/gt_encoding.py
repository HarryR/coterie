#!/usr/bin/python3
# Is a G_T element the same thing in two pairing libraries?
#
# The scheme serialises exactly one G_T element, the derived point K, to feed H_rho and the KDF
# (coterie/hazmat/hashes.py). Everything else is a pairing-product equality, which no library
# disagrees about. For K, two things can differ between libraries:
#   1. the REPRESENTATION of F_p^12: which basis the twelve coefficients are in
#   2. the VALUE: fast libraries finish the pairing with a multiple of the exponent (p^12-1)/r,
#      which a product check cannot see
# This script measures both, on the two curves the package runs on:
#   BN254 (Ethereum's alt_bn128): py_ecc against mcl, and arkworks' ark-bn254 read from its
#     source, since nothing runs it from Python
#   BLS12-381: py_ecc against mcl and against arkworks, all three run
# On both curves the fast libraries agree with each other and py_ecc is the outlier.
#
# Needs py_ecc, and for the comparisons mclbn256 (mcl, BN254), pymcl (mcl, BLS12-381) and
# py_arkworks_bls12381. Whatever is missing is skipped.
# Run from sketch/:  make checks
import ctypes
import hashlib
import time
from typing import Callable, TypeVar
from py_ecc import optimized_bn128 as bn
from py_ecc.fields import optimized_bn128_FQ12 as FQ12

T = TypeVar('T')

p = bn.field_modulus
r = bn.curve_order
z = 4965661367192848881                         # the BN parameter: p and r are polynomials in z
assert p == 36*z**4 + 36*z**3 + 24*z**2 + 6*z + 1 and r == 36*z**4 + 36*z**3 + 18*z**2 + 6*z + 1

# ---- 1. representation ----------------------------------------------------------------------
# py_ecc:   F_p^12 = F_p[w] / (w^12 - 18 w^6 + 82),  an element is a_0 + a_1 w + ... + a_11 w^11
# the tower used by mcl, arkworks and gnark:
#           F_p^2  = F_p[u]   / (u^2 + 1)
#           F_p^6  = F_p^2[v] / (v^3 - (9 + u))
#           F_p^12 = F_p^6[w] / (w^2 - v)
# so w^6 = v^3 = 9 + u, i.e. u = w^6 - 9, and indeed (w^6 - 9)^2 = w^12 - 18 w^6 + 81 = -1.
# py_ecc embeds the twist with the same u = w^6 - 9, so this is the natural identification.
_w = FQ12([0, 1] + [0]*10)
assert _w**12 - _w**6*18 + FQ12([82] + [0]*11) == FQ12.zero()

def to_tower(e: FQ12) -> tuple[int, ...]:
    """The twelve tower coefficients, ordered as mcl prints them: for the w-power k in (0, 1),
    for the v-power j in (0, 1, 2), the F_p^2 coefficient as (real, imaginary).
    Six multiplications by 9 and six additions in F_p."""
    a = [int(c) for c in e.coeffs]
    out = []
    for k in (0, 1):
        for j in (0, 1, 2):
            i = 2*j + k                         # w^i = v^j w^k for i < 6
            out += [(a[i] + 9*a[i + 6]) % p, a[i + 6]]      # w^(i+6) = w^i (9 + u)
    return tuple(out)

# ---- mcl, through its C interface --------------------------------------------------------------
class Fp(ctypes.Structure): _fields_ = [("d", ctypes.c_uint64*4)]
class Fr(ctypes.Structure): _fields_ = [("d", ctypes.c_uint64*4)]
class G1(ctypes.Structure): _fields_ = [("x", Fp), ("y", Fp), ("z", Fp)]
class G2(ctypes.Structure): _fields_ = [("x", Fp*2), ("y", Fp*2), ("z", Fp*2)]
class GT(ctypes.Structure): _fields_ = [("d", Fp*12)]

def load_mcl() -> ctypes.CDLL:
    import mclbn256.mclbn256 as wrapper         # loads the bundled libmclbn256
    lib: ctypes.CDLL = wrapper.loaded_libraries['libmclbn256']
    # mcl's default "BN254" is a DIFFERENT curve (Beuchat et al.), which is what the Python
    # wrapper selects. Ethereum's curve is curve 4, MCL_BN_SNARK1.
    MCL_BN_SNARK1 = 4
    assert lib.mclBn_init(MCL_BN_SNARK1, wrapper.MCLBN_COMPILED_TIME_VAR) == 0, "this build has no BN_SNARK1"
    for name in ("mclBnG1_setStr", "mclBnG2_setStr", "mclBnFr_setStr"):
        getattr(lib, name).argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int]
    lib.mclBnGT_getStr.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_int]
    lib.mclBnGT_getStr.restype = ctypes.c_size_t
    return lib

def mcl_values(lib: ctypes.CDLL, e: GT) -> tuple[int, ...]:
    buf = ctypes.create_string_buffer(4096)
    n = lib.mclBnGT_getStr(buf, len(buf), ctypes.byref(e), 10)
    assert n > 0
    return tuple(int(t) for t in buf.value.decode().split())

def mcl_generators(lib: ctypes.CDLL) -> tuple[G1, G2]:
    P, Q = G1(), G2()
    g1 = bn.normalize(bn.G1); g2 = bn.normalize(bn.G2)
    s1 = f"1 {int(g1[0])} {int(g1[1])}".encode()
    s2 = "1 {} {} {} {}".format(*(int(c) for c in g2[0].coeffs), *(int(c) for c in g2[1].coeffs)).encode()
    assert lib.mclBnG1_setStr(ctypes.byref(P), s1, len(s1), 10) == 0
    assert lib.mclBnG2_setStr(ctypes.byref(Q), s2, len(s2), 10) == 0
    return P, Q

def timed(f: Callable[[], T], repeat: int = 1) -> tuple[T, float]:
    """The result of f, and the mean time of one call in seconds."""
    t0 = time.perf_counter()
    out = f()
    for _ in range(repeat - 1):
        f()
    return out, (time.perf_counter() - t0)/repeat

def bn254() -> None:
    print("==== BN254 ====")
    # py_ecc finishes with exactly (p^12 - 1)/r: the reduced optimal ate pairing, no multiple
    e_py, t_pairing = timed(lambda: bn.pairing(bn.G2, bn.G1))
    assert e_py**r == FQ12.one() and e_py != FQ12.one()
    tower_py, t_convert = timed(lambda: to_tower(e_py), repeat=1000)
    print(f"py_ecc: pairing {t_pairing*1e3:.0f} ms; change of basis to the tower {t_convert*1e6:.1f} us")

    # ---- 2. value: mcl ----
    try:
        lib = load_mcl()
    except ImportError:
        print("mclbn256 is not installed: nothing to compare py_ecc with")
        return
    P, Q = mcl_generators(lib)
    e_mcl = GT()
    _, t_mcl = timed(lambda: lib.mclBn_pairing(ctypes.byref(e_mcl), ctypes.byref(P), ctypes.byref(Q)), repeat=200)
    tower_mcl = mcl_values(lib, e_mcl)
    print(f"mcl:    pairing {t_mcl*1e3:.2f} ms")
    same = tower_mcl == tower_py
    print("\nmcl's e(G1, G2) == py_ecc's e(G1, G2) after the change of basis:", same)

    # what arkworks computes, from its source (ec/src/models/bn/mod.rs): the hard part is
    #   lambda = q^3 (12z^3 + 6z^2 + 4z - 1) + q^2 (12z^3 + 6z^2 + 6z) + q (12z^3 + 6z^2 + 4z) + (12z^3 + 12z^2 + 6z + 1)
    # which its comment says is 2z (6z^2 + 3z + 1) (q^4 - q^2 + 1)/r
    lam = p**3*(12*z**3 + 6*z**2 + 4*z - 1) + p**2*(12*z**3 + 6*z**2 + 6*z) + p*(12*z**3 + 6*z**2 + 4*z) + (12*z**3 + 12*z**2 + 6*z + 1)
    c_ark = 2*z*(6*z**2 + 3*z + 1)
    assert (p**4 - p**2 + 1) % r == 0 and lam == c_ark*((p**4 - p**2 + 1)//r)
    print(f"arkworks' final exponentiation is (p^12-1)/r times c = 2z(6z^2+3z+1), a {c_ark.bit_length()}-bit number; c mod r != 1:", c_ark % r != 1)

    # G_T is cyclic of order r, so the two can only differ by an exponent. Try the likely ones:
    # 1, the arkworks multiple, small multiples, the inverse, and Frobenius powers p^k mod r
    candidates = {"1": 1, "2": 2, "3": 3, "6": 6, "-1": r - 1}
    for k in range(1, 12):
        candidates[f"p^{k}"] = pow(p, k, r)
    for name, c in list(candidates.items()):
        candidates["c" if name == "1" else f"{name} * c"] = c*c_ark % r
    found = [name for name, c in candidates.items() if to_tower(e_py**c) == tower_mcl]
    print("mcl's value is py_ecc's raised to:", found or "none of the candidates tried")
    assert found == ["c"], "mcl no longer finishes with the same multiple as arkworks"

    # the same on other points, to rule out a coincidence at the generators
    a, b = 0x1234567, 0x89abcde
    Pa, Qb, e2 = G1(), G2(), GT()
    fa, fb, fc = Fr(), Fr(), Fr()
    for fr, v in ((fa, a), (fb, b), (fc, pow(c_ark, -1, r))):
        s = str(v).encode()
        assert lib.mclBnFr_setStr(ctypes.byref(fr), s, len(s), 10) == 0
    lib.mclBnG1_mul(ctypes.byref(Pa), ctypes.byref(P), ctypes.byref(fa))
    lib.mclBnG2_mul(ctypes.byref(Qb), ctypes.byref(Q), ctypes.byref(fb))
    lib.mclBn_pairing(ctypes.byref(e2), ctypes.byref(Pa), ctypes.byref(Qb))
    assert mcl_values(lib, e2) == to_tower(e_py**(a*b*c_ark % r))
    print("  and on ([a]G1, [b]G2): mcl == py_ecc ^ (a b c) in the tower basis")

    # the correction in the other direction: mcl's value to the exact reduced pairing
    fixed = GT()
    _, t_fix = timed(lambda: lib.mclBnGT_pow(ctypes.byref(fixed), ctypes.byref(e_mcl), ctypes.byref(fc)), repeat=200)
    assert mcl_values(lib, fixed) == tower_py
    print(f"  mcl ^ (c^-1 mod r) == py_ecc exactly; that exponentiation costs mcl {t_fix*1e3:.2f} ms")

    # ---- 3. the canonical form, and what it costs each library ----
    # Canonical for BN254 is what the fast libraries compute: tower basis, the pairing to the
    # power c, coefficients little-endian in arkworks' order. mcl needs nothing but the byte
    # order; py_ecc needs the change of basis and one exponentiation.
    _, t_pow = timed(lambda: e_py**c_ark)
    assert to_tower(e_py**c_ark) == tower_mcl
    mcl_bytes = b"".join(c.to_bytes(32, 'little') for c in tower_mcl)
    print(f"\npy_ecc: raising to c costs {t_pow*1e3:.1f} ms, against {t_pairing*1e3:.0f} ms for its pairing")
    from coterie.hazmat.curve.bn254 import BN254, GT as PackageGT
    assert BN254.encode(PackageGT(e_py)) == mcl_bytes
    print("coterie's BN254.encode(e(G1, G2)) is byte for byte mcl's native value in arkworks' serialisation:")
    print("  first 32 of 384 bytes:", mcl_bytes[:32].hex())
    print("  sha256               :", hashlib.sha256(mcl_bytes).hexdigest())
    print("arkworks was NOT run (no Rust toolchain here). From its source it uses the same tower and the")
    print("  same multiple c, so it should give these bytes.")

def bls12_381() -> None:
    print("\n==== BLS12-381 ====")
    from py_ecc import optimized_bls12_381 as bls
    from py_ecc.fields import optimized_bls12_381_FQ12 as BFQ12
    from coterie.hazmat.curve.bls12_381 import BLS12_381, GT as PackageGT, gt_tower
    try:
        import py_arkworks_bls12381 as ark
        import pymcl
    except ImportError:
        print("py_arkworks_bls12381 or pymcl is not installed: nothing to compare py_ecc with")
        return
    q, x = bls.curve_order, -0xd201000000010000
    assert q == x**4 - x**2 + 1

    def le(coefficients: tuple[int, ...]) -> bytes:
        return b"".join(c.to_bytes(48, 'little') for c in coefficients)

    # arkworks and mcl, both run. arkworks prints an Fq12 as the hex of its serialisation
    e_ark, t_ark = timed(lambda: ark.GT.pairing(ark.G1Point(), ark.G2Point()), repeat=200)
    e_mcl, t_mcl = timed(lambda: pymcl.pairing(pymcl.g1, pymcl.g2), repeat=200)
    ark_bytes, mcl_bytes = bytes.fromhex(str(e_ark)), e_mcl.serialize()
    print(f"arkworks: pairing {t_ark*1e3:.2f} ms;  mcl: pairing {t_mcl*1e3:.2f} ms")
    print(f"arkworks' e(G1, G2) == mcl's, all {len(ark_bytes)} bytes:", ark_bytes == mcl_bytes)
    assert ark_bytes == mcl_bytes and len(ark_bytes) == 576
    a, b = 0x1234567, 0x89abcde
    ark2 = bytes.fromhex(str(ark.GT.pairing(ark.G1Point()*ark.Scalar(a), ark.G2Point()*ark.Scalar(b))))
    mcl2 = pymcl.pairing(pymcl.g1*pymcl.Fr(a), pymcl.g2*pymcl.Fr(b)).serialize()
    assert ark2 == mcl2
    print("  and on ([a]G1, [b]G2)")

    # py_ecc: F_p[w]/(w^12 - 2 w^6 + 2), so w^6 = 1 + u; the tower has v^3 = 1 + u
    e_py, t_pairing = timed(lambda: bls.pairing(bls.G2, bls.G1))
    assert e_py**q == BFQ12.one() and e_py != BFQ12.one()
    print(f"py_ecc: pairing {t_pairing*1e3:.0f} ms")
    print("py_ecc's e(G1, G2) == arkworks' after the change of basis:", le(gt_tower(e_py)) == ark_bytes)
    candidates = {"1": 1, "3": 3, "-1": q - 1, "-3": q - 3, "2": 2, "6": 6}
    found = [name for name, c in candidates.items() if le(gt_tower(e_py**c)) == ark_bytes]
    print("arkworks' and mcl's value is py_ecc's raised to:", found or "none of the candidates tried")
    assert found == ["-3"], "the fast libraries no longer relate to py_ecc by -3"
    assert le(gt_tower(e_py**(q - 3*a*b % q))) == ark2

    _, t_fix = timed(lambda: e_py.inv()**3, repeat=20)
    print(f"py_ecc: inverting and cubing costs {t_fix*1e3:.2f} ms, against {t_pairing*1e3:.0f} ms for its pairing")
    cv = BLS12_381()
    assert BLS12_381.encode(PackageGT(e_py)) == ark_bytes
    assert BLS12_381.encode(cv.G1) == ark.G1Point().to_compressed_bytes()
    assert BLS12_381.encode(cv.G2) == ark.G2Point().to_compressed_bytes()
    print("coterie's BLS12_381.encode is byte for byte arkworks' for e(G1, G2), and for G1 and G2 compressed:")
    print("  first 16 of 576 bytes:", ark_bytes[:16].hex())
    print("  sha256               :", hashlib.sha256(ark_bytes).hexdigest())

if __name__ == "__main__":
    bn254()
    bls12_381()
