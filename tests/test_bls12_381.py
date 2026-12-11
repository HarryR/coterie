# The same scheme code on BLS12-381 through py_ecc. A smoke suite, like test_bn254.py; the
# exhaustive tests stay on the symbolic curve. Encodings are checked against arkworks itself
# when its Python bindings are installed.
# Run from sketch/:  make test
import hashlib
import importlib.util
import unittest
from dataclasses import replace

if importlib.util.find_spec("py_ecc") is None:          # py_ecc is an optional dependency
    raise unittest.SkipTest("py_ecc is not installed")

from coterie.construction import scheme
from coterie.hazmat import sig, zipe
from coterie.hazmat.curve.bls12_381 import BLS12_381, gt_tower, p, q, x
from coterie.hazmat.params import params
from coterie import suite as suites
from coterie.construction.policy import encode_pinned
from coterie.construction.proof import Proof
from coterie.hazmat.zipe import inner

HAVE_ARKWORKS = importlib.util.find_spec("py_arkworks_bls12381") is not None


class Curve(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cv = BLS12_381()

    def test_parameters(self) -> None:
        self.assertEqual(q, x**4 - x**2 + 1)
        self.assertEqual(p, (x - 1)**2*q//3 + x)

    def test_pairing_product(self) -> None:
        # one Miller loop per term and one final exponentiation give the product of the pairings,
        # including a term with the identity
        cv = self.cv
        a, b = cv.random_scalar(nonzero=True), cv.random_scalar(nonzero=True)
        terms = [(cv.G1*a, cv.G2), (cv.G1, cv.G2*b), (cv.G1*0, cv.G2)]
        self.assertEqual(cv.pairing_product(terms), cv.pairing(*terms[0]) * cv.pairing(*terms[1]))
        self.assertEqual(cv.encode(cv.pairing_product(terms)), cv.encode(cv.pairing(cv.G1, cv.G2)**(a + b)))
        self.assertTrue(cv.pairing_check([(cv.G1*a, cv.G2), (-cv.G1, cv.G2*a)]))
        self.assertFalse(cv.pairing_check([(cv.G1*a, cv.G2), (cv.G1, cv.G2*a)]))

    def test_pairing_is_bilinear(self) -> None:
        cv = self.cv
        a, b = cv.random_scalar(), cv.random_scalar()
        self.assertEqual(cv.pairing(cv.G1*a, cv.G2*b), cv.pairing(cv.G1, cv.G2)**(a*b))
        self.assertTrue(cv.pairing(cv.G1*0, cv.G2).is_identity())
        self.assertFalse(cv.pairing(cv.G1, cv.G2).is_identity())

    def test_hash_to_g1(self) -> None:
        H = self.cv.hash_to_g1(b"coterie/H")
        self.assertFalse(H.is_identity())
        self.assertTrue((H*q).is_identity())                # in the subgroup: the cofactor is cleared
        self.assertEqual(H, BLS12_381().hash_to_g1(b"coterie/H"))
        self.assertNotEqual(H, self.cv.hash_to_g1(b"something else"))

    def test_encoding_sizes(self) -> None:
        cv = self.cv
        a = cv.random_scalar()
        self.assertEqual([len(cv.encode(v)) for v in (cv.G1*a, cv.G2*a, cv.pairing(cv.G1, cv.G2), a)], [48, 96, 576, 32])
        self.assertNotEqual(cv.encode(cv.G1*a), cv.encode(-(cv.G1*a)))

    def test_canonical_GT(self) -> None:
        # The canonical form for BLS12-381: the 576 bytes arkworks and mcl both return for
        # e(G1, G2), which py_ecc reaches by a change of basis and raising to -3
        cv = self.cv
        e = cv.pairing(cv.G1, cv.G2)
        encoded = cv.encode(e)
        self.assertEqual(encoded[:16].hex(), "b68917caaa0543a808c53908f694d1b6")
        self.assertEqual(hashlib.sha256(encoded).hexdigest(), "ff9912603bb02b77bc6ec1deaeddf9d1fee40ac17a781fb13c9c6e7a9f74d22b")
        self.assertEqual(gt_tower(e.v ** q), (1,) + (0,)*11)      # the identity, in the tower basis
        k = cv.random_scalar()
        self.assertEqual(cv.encode(e**k), cv.encode(cv.pairing(cv.G1*k, cv.G2)))

    @unittest.skipUnless(HAVE_ARKWORKS, "py_arkworks_bls12381 is not installed")
    def test_encodings_against_arkworks(self) -> None:
        import py_arkworks_bls12381 as ark
        cv = self.cv
        k = 0x1234567
        self.assertEqual(cv.encode(cv.G1*k), (ark.G1Point()*ark.Scalar(k)).to_compressed_bytes())
        self.assertEqual(cv.encode(cv.G2*k), (ark.G2Point()*ark.Scalar(k)).to_compressed_bytes())
        live = bytes.fromhex(str(ark.GT.pairing(ark.G1Point()*ark.Scalar(k), ark.G2Point())))
        self.assertEqual(cv.encode(cv.pairing(cv.G1*k, cv.G2)), live)


class Scheme(unittest.TestCase):
    """Two id bits. Members 00, 01, 10; 01 is the sender."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = pp = params(BLS12_381(), 2)
        cls.ask, cls.apk = scheme.arb_setup(pp)
        cls.mpk, cls.msk = scheme.issuer_setup(pp)
        cls.sigma = scheme.certify(pp, cls.ask, cls.mpk)
        cls.keys = {b: scheme.issue(pp, cls.msk, b) for b in [(0, 0), (0, 1), (1, 0)]}
        cls.sender = (0, 1)
        cls.beta, cls.key = scheme.broadcast(pp, cls.mpk, cls.sigma, cls.keys[cls.sender], 1)   # to 0*

    def test_building_blocks(self) -> None:
        pp, cv = self.pp, self.pp.curve
        key = self.keys[(0, 1)]
        self.assertTrue(scheme.accept_key(pp, self.mpk, key, (0, 1)))
        self.assertFalse(zipe.key_verify(pp, self.mpk, replace(key, y=(1, 1, 1))))
        for x_ in [(1, -1, 1), (1, 0, 0), (-1, 0, 1)]:
            ct, K = zipe.enc(pp, self.mpk, x_)
            self.assertEqual(zipe.dec(pp, key, ct) == K, inner(x_, key.y) == 0, x_)
        M2, sigma2 = sig.adapt(pp, self.mpk.vector(), self.sigma, cv.random_scalar(nonzero=True))
        self.assertTrue(sig.verify(pp, self.apk, M2, sigma2))
        self.assertFalse(sig.verify(pp, self.apk, M2, self.sigma))

    def test_arbitrator_accepts(self) -> None:
        self.assertIsNone(scheme.arb_check_failure(self.pp, self.apk, self.beta))

    def test_the_subtree_gets_the_key_and_nobody_else(self) -> None:
        self.assertEqual(scheme.receive(self.pp, self.mpk, self.keys[(0, 0)], self.beta), self.key)
        self.assertEqual(scheme.receive_failure(self.pp, self.mpk, self.keys[(1, 0)], self.beta), "miss")

    def test_size(self) -> None:
        # the counts of 3.6 with this curve's sizes: 4l + 16 elements of G2 at 96 bytes and
        # l + 5 of G1 at 48, which is 432l + 1776
        cv, beta, l = self.pp.curve, self.beta, self.pp.l
        assert beta.sigma is not None
        elements = [*beta.mpk.vector(), beta.sigma.Z, beta.sigma.Y1, beta.sigma.Y2, *beta.ct.C0,
                    *(C_ij for C_i in beta.ct.C for C_ij in C_i), *beta.K0, *beta.K1,
                    *(P_kj for P_k in beta.P for P_kj in P_k), *beta.Q, beta.S]
        self.assertEqual(sum(len(cv.encode(v)) for v in elements), 432*l + 1776)
        # and the proof: 9l + 8 scalars of 32 bytes, 26 of them at two id bits
        pi = beta.pi
        assert isinstance(pi, Proof)
        scalars = [pi.c, *pi.common, *(s for bit in pi.bits for s in (bit.d1, bit.d2, *bit.z[0], *bit.z[1], *bit.z[2]))]
        self.assertEqual((len(scalars), pi.field_elements()), (9*l + 8,)*2)
        self.assertEqual(sum(len(cv.encode(s)) for s in scalars), 288*l + 256)
        self.assertEqual(suites.bls12_381(l).broadcast_size, 432*l + 1776 + 288*l + 256)

    def test_not_a_subtree(self) -> None:
        beta, _ = scheme.broadcast_vector(self.pp, self.mpk, self.sigma, self.keys[self.sender],
                                          encode_pinned(self.sender, (False, True)))
        self.assertEqual(scheme.check_failure(self.pp, beta.mpk, beta), "V3")


if __name__ == "__main__":
    unittest.main()
