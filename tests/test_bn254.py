# The same scheme code on a real curve: BN254 through py_ecc. A smoke suite, because py_ecc
# takes about a quarter of a second per pairing; the exhaustive tests stay on the symbolic
# curve. Also checks the measured size of a broadcast against the draft's counts (3.6, 6.9).
# Run from sketch/:  make test
import hashlib
import importlib.util
import unittest
from dataclasses import replace

if importlib.util.find_spec("py_ecc") is None:          # py_ecc is an optional dependency
    raise unittest.SkipTest("py_ecc is not installed")

from py_ecc import optimized_bn128 as bn
from coterie.construction import scheme
from coterie.hazmat import sig, zipe
from coterie.hazmat.curve.bn254 import BN254, GT_MULTIPLE, gt_tower, p, q, z
from coterie.hazmat.params import params
from coterie.construction.policy import encode, encode_pinned
from coterie.construction.proof import Proof, prove, verify
from coterie.hazmat.zipe import add, inner, scale


class Curve(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cv = BN254()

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

    def test_scalars(self) -> None:
        a, b = self.cv.random_scalar(nonzero=True), self.cv.random_scalar()
        self.assertEqual(1/a * a, 1)
        self.assertEqual(a - a, 0)
        self.assertEqual(1 - 2*(a - a + 1), q - 1)
        self.assertEqual(sum([a, b]), a + b)
        self.assertEqual(self.cv.G1*a + self.cv.G1*b, self.cv.G1*(a + b))
        self.assertTrue((self.cv.G2*a - self.cv.G2*a).is_identity())

    def test_hash_to_g1(self) -> None:
        H = self.cv.hash_to_g1(b"coterie/H")
        self.assertTrue(bn.is_on_curve(H.pt, bn.b))
        self.assertFalse(H.is_identity())
        self.assertEqual(H, BN254().hash_to_g1(b"coterie/H"))
        self.assertNotEqual(H, self.cv.hash_to_g1(b"something else"))

    def test_hash_to_scalar(self) -> None:
        cv = self.cv
        K = cv.pairing(cv.G1, cv.G2)**cv.random_scalar()
        self.assertEqual(cv.hash_to_scalar(b"t", K), cv.hash_to_scalar(b"t", K))
        self.assertNotEqual(cv.hash_to_scalar(b"t", K), cv.hash_to_scalar(b"u", K))
        self.assertFalse(cv.is_zero(cv.hash_to_scalar(b"t", K)))

    def test_encoding_sizes(self) -> None:
        cv = self.cv
        a = cv.random_scalar()
        self.assertEqual([len(cv.encode(x)) for x in (cv.G1*a, cv.G2*a, cv.pairing(cv.G1, cv.G2), a)], [32, 64, 384, 32])
        self.assertNotEqual(cv.encode(cv.G1*a), cv.encode(-(cv.G1*a)))     # same x, the flag differs
        self.assertNotEqual(cv.encode(cv.G2*a), cv.encode(-(cv.G2*a)))

    def test_canonical_GT(self) -> None:
        # Draft section 8. The bytes of e(G1, G2) in the canonical form for BN254: what arkworks
        # and mcl compute natively, which py_ecc reaches by a change of basis and one
        # exponentiation. experiments/gt_encoding.py checks the same value against mcl itself.
        cv = self.cv
        self.assertEqual(p, 36*z**4 + 36*z**3 + 24*z**2 + 6*z + 1)
        self.assertEqual(q, 36*z**4 + 36*z**3 + 18*z**2 + 6*z + 1)
        e = cv.pairing(cv.G1, cv.G2)
        encoded = cv.encode(e)
        self.assertEqual(encoded[:32].hex(), "950e879d73631f5eb5788589eb5f7ef8d63e0a28de1ba00dfe4ca9ed3f252b26")
        self.assertEqual(hashlib.sha256(encoded).hexdigest(), "e109983de6d3ff0d8d4e1236dd4d91d2a313d7e7a22e3a15062b6759ad70331c")
        # the tower's defining relations: u^2 = -1, and the multiple is not 1 in the exponent
        self.assertNotEqual(GT_MULTIPLE % q, 1)
        self.assertEqual(gt_tower(e.v ** q), (1,) + (0,)*11)      # the identity, in the tower basis
        # encoding is compatible with the group law: encode(e^k) is the encoding of the canonical value to the k
        k = cv.random_scalar()
        self.assertEqual(cv.encode(e**k), cv.encode(cv.pairing(cv.G1*k, cv.G2)))


class BuildingBlocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = params(BN254(), 2)

    def test_base_layer(self) -> None:
        pp = self.pp
        mpk, msk = zipe.setup(pp, 3)
        y = (0, 1, 1)
        key = zipe.keygen(pp, msk, y)
        self.assertTrue(zipe.key_verify(pp, mpk, key))
        self.assertFalse(zipe.key_verify(pp, mpk, replace(key, y=(1, 1, 1))))
        self.assertFalse(zipe.key_verify(pp, mpk, zipe.keygen(pp, msk, y, r=0)))
        for x in [(1, -1, 1), (1, 0, 0), (-1, 0, 1)]:
            ct, K = zipe.enc(pp, mpk, x)
            self.assertEqual(zipe.dec(pp, key, ct) == K, inner(x, y) == 0, x)

    def test_certificate(self) -> None:
        pp, cv = self.pp, self.pp.curve
        ask, apk = sig.keygen(pp, 3)
        M = [cv.G2*cv.random_scalar() for _ in range(3)]
        sigma = sig.sign(pp, ask, M)
        self.assertTrue(sig.verify(pp, apk, M, sigma))
        M2, sigma2 = sig.adapt(pp, M, sigma, cv.random_scalar(nonzero=True))
        self.assertTrue(sig.verify(pp, apk, M2, sigma2))
        self.assertFalse(sig.verify(pp, apk, M2, sigma))
        self.assertFalse(sig.verify(pp, apk, [M[1], M[0], M[2]], sigma))


class Scheme(unittest.TestCase):
    """Two id bits. Members 00, 01, 10; 01 is the sender."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = pp = params(BN254(), 2)
        cls.ask, cls.apk = scheme.arb_setup(pp)
        cls.mpk, cls.msk = scheme.issuer_setup(pp)
        cls.sigma = scheme.certify(pp, cls.ask, cls.mpk)
        cls.keys = {b: scheme.issue(pp, cls.msk, b) for b in [(0, 0), (0, 1), (1, 0)]}
        cls.sender = (0, 1)
        cls.beta, cls.key = scheme.broadcast(pp, cls.mpk, cls.sigma, cls.keys[cls.sender], 1)   # to 0*

    def test_member_accepts_only_their_own_key(self) -> None:
        self.assertTrue(scheme.accept_key(self.pp, self.mpk, self.keys[(0, 1)], (0, 1)))
        self.assertFalse(scheme.accept_key(self.pp, self.mpk, self.keys[(0, 1)], (0, 0)))

    def test_arbitrator_accepts(self) -> None:
        self.assertIsNone(scheme.arb_check_failure(self.pp, self.apk, self.beta))

    def test_the_subtree_gets_the_key_and_nobody_else(self) -> None:
        self.assertEqual(len(self.key), 32)
        self.assertEqual(scheme.receive(self.pp, self.mpk, self.keys[(0, 0)], self.beta), self.key)
        self.assertEqual(scheme.receive(self.pp, self.mpk, self.keys[(0, 1)], self.beta), self.key)
        self.assertEqual(scheme.receive_failure(self.pp, self.mpk, self.keys[(1, 0)], self.beta), "miss")

    def test_size_matches_the_draft(self) -> None:
        # 3.6: 4l + 16 elements of G2 and l + 5 of G1, which is 288l + 1184 bytes. What the
        # arbitrator has to pass on to members is A_1' and everything outside mpk' and sigma':
        # 2l + 8 and l + 4, which is 160l + 640 (6.9)
        cv, beta, l = self.pp.curve, self.beta, self.pp.l
        rest = [*beta.ct.C0, *(C_ij for C_i in beta.ct.C for C_ij in C_i), *beta.K0, *beta.K1,
                *(P_kj for P_k in beta.P for P_kj in P_k), *beta.Q, beta.S]
        assert beta.sigma is not None
        to_arbitrator = [*beta.mpk.vector(), beta.sigma.Z, beta.sigma.Y1, beta.sigma.Y2, *rest]
        delivery = beta.for_members()
        to_members = [delivery.A1, *rest]
        self.assertEqual(sum(len(cv.encode(x)) for x in to_arbitrator), 288*l + 1184)
        self.assertEqual(sum(len(cv.encode(x)) for x in to_members), 160*l + 640)

    def test_not_a_subtree(self) -> None:
        # pin the second bit and not the first
        beta, _ = scheme.broadcast_vector(self.pp, self.mpk, self.sigma, self.keys[self.sender],
                                          encode_pinned(self.sender, (False, True)))
        self.assertEqual(scheme.check_failure(self.pp, beta.mpk, beta), "V3")

    def test_key_from_another_issuer(self) -> None:
        _, other_msk = scheme.issuer_setup(self.pp)
        key = scheme.issue(self.pp, other_msk, self.sender)
        beta, _ = scheme.broadcast(self.pp, self.mpk, self.sigma, key, 1)
        self.assertEqual(scheme.check_failure(self.pp, beta.mpk, beta), "V2")

    def test_uncertified_issuer(self) -> None:
        other_mpk, other_msk = scheme.issuer_setup(self.pp)
        key = scheme.issue(self.pp, other_msk, self.sender)
        beta, _ = scheme.broadcast(self.pp, other_mpk, self.sigma, key, 1)
        self.assertEqual(scheme.arb_check_failure(self.pp, self.apk, beta), "V1")

    def test_s_is_zero(self) -> None:
        x = encode(self.sender, 1)
        draft = scheme.prepare(self.pp, self.mpk, self.sigma, self.keys[self.sender], x)
        stmt = replace(draft.stmt, ct=zipe.ciphertext(draft.mpk, x, 0))
        pi = prove(self.pp, stmt, replace(draft.witness, s=0), strict=False)
        self.assertTrue(verify(self.pp, stmt, pi))
        empty = replace(draft, stmt=stmt).broadcast(pi)
        self.assertEqual(scheme.check_failure(self.pp, empty.mpk, empty), "V0")

    def test_proof(self) -> None:
        # the real transcript on a real curve: 9l + 8 field elements, bound to the statement
        pi = self.beta.pi
        assert isinstance(pi, Proof)
        stmt = scheme.statement(self.beta.mpk, self.beta)
        self.assertEqual(pi.field_elements(), 9*self.pp.l + 8)
        self.assertTrue(verify(self.pp, stmt, pi))
        self.assertFalse(verify(self.pp, stmt, replace(pi, c=pi.c + 1)))
        self.assertFalse(verify(self.pp, replace(stmt, pk=stmt.pk.scaled(2)), pi))
        self.assertEqual(sum(len(self.pp.curve.encode(s)) for s in (pi.c, *pi.common)) + 32*7*self.pp.l, 288*self.pp.l + 256)

    def test_colluding_arbitrator(self) -> None:
        # 5.7 on a real curve: the arbitrator certifies W_i + [delta_i]U with <delta, y_00> = 0
        pp = self.pp
        me = (0, 0)
        delta = [1, -1, 0]
        doctored = replace(self.mpk, W=tuple(add(W_i, scale(self.mpk.U, d_i)) for W_i, d_i in zip(self.mpk.W, delta)))
        beta, _ = scheme.broadcast_vector(pp, doctored, scheme.certify(pp, self.ask, doctored), self.keys[me],
                                          encode(me, 0))
        self.assertIsNone(scheme.arb_check_failure(pp, self.apk, beta))
        # claimed target: everyone. Under the real key 00 derives the point and 01, 10 do not.
        # 00's own Check, against their own [rho]mpk, refuses it
        self.assertEqual({b: scheme.receive_failure(pp, self.mpk, key, beta) for b, key in self.keys.items()},
                         {(0, 0): "V3", (0, 1): "miss", (1, 0): "miss"})


if __name__ == "__main__":
    unittest.main()
