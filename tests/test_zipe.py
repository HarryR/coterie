# DRAFTv2.md sections 2.1 and 2.2: the base layer, and checking a key against the public key.
# Run from sketch/:  /usr/bin/python3 -m unittest tests.test_zipe
import itertools
import unittest
from coterie.common import inner_prod, secret
from coterie.zipe import (zipe_setup, zipe_keygen, zipe_encrypt, zipe_decrypt, zipe_key_verify, zipe_point,
                          zipe_mpk_rerand, zipe_mpk_vector, zipe_mpk_from_vector)

N = 3


class BaseLayer(unittest.TestCase):
    def setUp(self) -> None:
        self.msk, self.mpk = zipe_setup(N)

    def test_decrypts_iff_inner_product_is_zero(self) -> None:
        vectors = list(itertools.product([-1, 0, 1], repeat=N))
        keys = {y: zipe_keygen(self.msk, y) for y in [(0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, 1)]}
        for x in vectors:
            ct, K = zipe_encrypt(self.mpk, x)
            for y, key in keys.items():
                with self.subTest(x=x, y=y):
                    self.assertEqual(zipe_decrypt(key, ct) == K, inner_prod(x, y) == 0)

    def test_derived_point(self) -> None:
        s = secret('s')
        _, K = zipe_encrypt(self.mpk, [0]*N, s)
        self.assertEqual(K, zipe_point(self.mpk, s))

    def test_two_failing_keys_do_not_pool(self) -> None:
        # neither key matches x, their sum would: the product of what they decrypt is not K^2
        x = [1, -1, 0]
        ct, K = zipe_encrypt(self.mpk, x)
        k1, k2 = zipe_keygen(self.msk, [1, 0, 1]), zipe_keygen(self.msk, [0, 1, 1])
        self.assertEqual(inner_prod(x, [1, 1, 2]), 0)
        self.assertNotEqual(zipe_decrypt(k1, ct) * zipe_decrypt(k2, ct), K * K)


class KeyVerify(unittest.TestCase):
    def setUp(self) -> None:
        self.msk, self.mpk = zipe_setup(N)

    def test_accepts_an_issued_key(self) -> None:
        self.assertTrue(zipe_key_verify(self.mpk, zipe_keygen(self.msk, [0, 1, 1])))

    def test_rejects_a_key_from_another_issuer(self) -> None:
        other_msk, _ = zipe_setup(N)
        self.assertFalse(zipe_key_verify(self.mpk, zipe_keygen(other_msk, [0, 1, 1])))

    def test_rejects_a_key_claiming_another_vector(self) -> None:
        key = zipe_keygen(self.msk, [0, 1, 1])
        key.y = [1, 1, 1]
        self.assertFalse(zipe_key_verify(self.mpk, key))

    def test_rejects_the_wrong_length(self) -> None:
        longer_msk, _ = zipe_setup(N + 1)
        self.assertFalse(zipe_key_verify(self.mpk, zipe_keygen(longer_msk, [0, 1, 1, 1])))

    def test_rejects_r_zero(self) -> None:
        # with r = 0 the key is [k]G1 and decrypts every target: step 2 of KeyVerify
        key = zipe_keygen(self.msk, [0, 1, 1], 0)
        ct, K = zipe_encrypt(self.mpk, [secret('x') for _ in range(N)])
        self.assertEqual(zipe_decrypt(key, ct), K)
        self.assertFalse(zipe_key_verify(self.mpk, key))


class Rerandomised(unittest.TestCase):
    def setUp(self) -> None:
        self.msk, self.mpk = zipe_setup(N)
        self.rho = secret('rho')
        self.shown = zipe_mpk_rerand(self.mpk, self.rho)

    def test_keys_still_verify(self) -> None:
        self.assertTrue(zipe_key_verify(self.shown, zipe_keygen(self.msk, [1, 0, 1])))

    def test_same_ciphertext_as_under_the_issuers_key(self) -> None:
        # Enc(rho*mpk, x; s) is Enc(mpk, x; rho*s), so original keys decrypt it
        x, s = [1, 0, 0], secret('s')
        ct, K = zipe_encrypt(self.shown, x, s)
        ct2, K2 = zipe_encrypt(self.mpk, x, self.rho*s)
        self.assertEqual((ct.C0, ct.C, K), (ct2.C0, ct2.C, K2))
        self.assertEqual(zipe_decrypt(zipe_keygen(self.msk, [0, 1, 1]), ct), K)
        self.assertNotEqual(zipe_decrypt(zipe_keygen(self.msk, [1, 1, 1]), ct), K)

    def test_vector_round_trip(self) -> None:
        M = zipe_mpk_vector(self.mpk)
        self.assertEqual(len(M), 2*N + 5)
        self.assertEqual(zipe_mpk_vector(zipe_mpk_from_vector(M)), M)


if __name__ == "__main__":
    unittest.main()
