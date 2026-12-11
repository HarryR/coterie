# paper/README.md sections 2.1 and 2.2: the base layer, and checking a key against the public key.
# Run from sketch/:  make test
import itertools
import unittest
from dataclasses import replace
from coterie.hazmat import zipe
from coterie.hazmat.zipe import MPK, inner
from tests.support import symbolic_params

N = 3


class BaseLayer(unittest.TestCase):
    def setUp(self) -> None:
        self.pp = symbolic_params(N - 1)
        self.mpk, self.msk = zipe.setup(self.pp, N)

    def test_decrypts_iff_inner_product_is_zero(self) -> None:
        vectors = list(itertools.product([-1, 0, 1], repeat=N))
        keys = {y: zipe.keygen(self.pp, self.msk, y) for y in [(0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, 1)]}
        for x in vectors:
            ct, K = zipe.enc(self.pp, self.mpk, x)
            for y, key in keys.items():
                with self.subTest(x=x, y=y):
                    self.assertEqual(zipe.dec(self.pp, key, ct) == K, inner(x, y) == 0)

    def test_derived_point(self) -> None:
        s = self.pp.curve.random_scalar()
        _, K = zipe.enc(self.pp, self.mpk, [0]*N, s=s)
        self.assertEqual(K, zipe.derived_point(self.pp, self.mpk, s))

    def test_exact_decryption_formula(self) -> None:
        # K^ = K * e(K0, [s]U)^(-<x, y>), and e(K0, [s]U) = e(G1, G2)^(s r a^T u v)
        cv = self.pp.curve
        x = [cv.random_scalar('x') for _ in range(N)]
        y = [cv.random_scalar('y') for _ in range(N)]
        s = cv.random_scalar()
        key = zipe.keygen(self.pp, self.msk, y)
        ct, K = zipe.enc(self.pp, self.mpk, x, s=s)
        E = zipe.e(self.pp, key.K0, zipe.scale(self.mpk.U, s))
        self.assertEqual(zipe.dec(self.pp, key, ct), K / E**inner(x, y))

    def test_pairing_product(self) -> None:
        # the product a backend computes with one final exponentiation is the product of the pairings
        cv = self.pp.curve
        terms = [(cv.G1*cv.random_scalar(), cv.G2*cv.random_scalar()) for _ in range(3)]
        expected = cv.pairing(*terms[0]) * cv.pairing(*terms[1]) * cv.pairing(*terms[2])
        self.assertEqual(cv.pairing_product(terms), expected)
        a = cv.random_scalar(nonzero=True)
        self.assertTrue(cv.pairing_check([(cv.G1*a, cv.G2), (-cv.G1, cv.G2*a)]))
        self.assertFalse(cv.pairing_check([(cv.G1*a, cv.G2), (cv.G1, cv.G2*a)]))

    def test_shifting_a_ciphertext_shifts_every_decryption(self) -> None:
        # Ciphertexts are malleable. Adding [d](A, W_1, ..., W_n) multiplies what EVERY key
        # decrypts by e(G1, T)^d, which whoever shifted it knows: the key equation, per key.
        # So a relay can make a member compute K * (a known factor) for someone else's K.
        cv = self.pp.curve
        d = cv.random_scalar('d', nonzero=True)
        x = [1, -1, 0]
        ct, K = zipe.enc(self.pp, self.mpk, x)
        shifted = replace(ct, C0=zipe.add(ct.C0, zipe.scale(self.mpk.A, d)),
                          C=tuple(zipe.add(C_i, zipe.scale(W_i, d)) for C_i, W_i in zip(ct.C, self.mpk.W)))
        factor = cv.pairing(cv.G1, self.mpk.T)**d
        for y in [(1, 1, 0), (0, 1, 1), (1, 0, 1)]:             # one that decrypts, two that do not
            key = zipe.keygen(self.pp, self.msk, y)
            self.assertEqual(zipe.dec(self.pp, key, shifted), zipe.dec(self.pp, key, ct) * factor)
        self.assertEqual(zipe.dec(self.pp, zipe.keygen(self.pp, self.msk, (1, 1, 0)), ct), K)

    def test_two_failing_keys_do_not_pool(self) -> None:
        # neither key matches x, their sum would: the product of what they decrypt is not K^2
        x = [1, -1, 0]
        ct, K = zipe.enc(self.pp, self.mpk, x)
        k1 = zipe.keygen(self.pp, self.msk, [1, 0, 1])
        k2 = zipe.keygen(self.pp, self.msk, [0, 1, 1])
        self.assertEqual(inner(x, [1, 1, 2]), 0)
        self.assertNotEqual(zipe.dec(self.pp, k1, ct) * zipe.dec(self.pp, k2, ct), K * K)


class KeyVerify(unittest.TestCase):
    def setUp(self) -> None:
        self.pp = symbolic_params(N - 1)
        self.mpk, self.msk = zipe.setup(self.pp, N)

    def test_accepts_an_issued_key(self) -> None:
        self.assertTrue(zipe.key_verify(self.pp, self.mpk, zipe.keygen(self.pp, self.msk, [0, 1, 1])))

    def test_rejects_a_key_from_another_issuer(self) -> None:
        _, other_msk = zipe.setup(self.pp, N)
        self.assertFalse(zipe.key_verify(self.pp, self.mpk, zipe.keygen(self.pp, other_msk, [0, 1, 1])))

    def test_rejects_a_key_claiming_another_vector(self) -> None:
        key = replace(zipe.keygen(self.pp, self.msk, [0, 1, 1]), y=(1, 1, 1))
        self.assertFalse(zipe.key_verify(self.pp, self.mpk, key))

    def test_rejects_the_wrong_length(self) -> None:
        _, longer_msk = zipe.setup(self.pp, N + 1)
        self.assertFalse(zipe.key_verify(self.pp, self.mpk, zipe.keygen(self.pp, longer_msk, [0, 1, 1, 1])))

    def test_rejects_r_zero(self) -> None:
        # with r = 0 the key is [k]G1 and decrypts every target: step 2 of KeyVerify
        key = zipe.keygen(self.pp, self.msk, [0, 1, 1], r=0)
        ct, K = zipe.enc(self.pp, self.mpk, [self.pp.curve.random_scalar('x') for _ in range(N)])
        self.assertEqual(zipe.dec(self.pp, key, ct), K)
        self.assertTrue(all(K0_i.is_identity() for K0_i in key.K0))
        self.assertFalse(zipe.key_verify(self.pp, self.mpk, key))


class Rerandomised(unittest.TestCase):
    def setUp(self) -> None:
        self.pp = symbolic_params(N - 1)
        self.mpk, self.msk = zipe.setup(self.pp, N)
        self.rho = self.pp.curve.random_scalar('rho')
        self.shown = self.mpk.scaled(self.rho)

    def test_keys_still_verify(self) -> None:
        self.assertTrue(zipe.key_verify(self.pp, self.shown, zipe.keygen(self.pp, self.msk, [1, 0, 1])))

    def test_same_ciphertext_as_under_the_issuers_key(self) -> None:
        # Enc(rho*mpk, x; s) is Enc(mpk, x; rho*s), so original keys decrypt it
        x, s = [1, 0, 0], self.pp.curve.random_scalar()
        ct, K = zipe.enc(self.pp, self.shown, x, s=s)
        self.assertEqual((ct, K), zipe.enc(self.pp, self.mpk, x, s=self.rho*s))
        self.assertEqual(zipe.dec(self.pp, zipe.keygen(self.pp, self.msk, [0, 1, 1]), ct), K)
        self.assertNotEqual(zipe.dec(self.pp, zipe.keygen(self.pp, self.msk, [1, 1, 1]), ct), K)

    def test_vector_round_trip(self) -> None:
        M = self.mpk.vector()
        self.assertEqual(len(M), 2*N + 5)
        self.assertEqual(MPK.from_vector(M), self.mpk)


if __name__ == "__main__":
    unittest.main()
