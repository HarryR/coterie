# paper/README.md section 2.3: the arbitrator's certificate, signatures on equivalence classes.
# Run from sketch/:  make test
import unittest
from coterie.hazmat import sig
from coterie.hazmat.curve import G2Point
from tests.support import symbolic_params

H = 4


class Certificate(unittest.TestCase):
    def message(self) -> list[G2Point]:
        cv = self.pp.curve
        return [cv.G2*cv.random_scalar('m') for _ in range(H)]

    def setUp(self) -> None:
        self.pp = symbolic_params(2)
        self.ask, self.apk = sig.keygen(self.pp, H)
        self.M = self.message()
        self.sigma = sig.sign(self.pp, self.ask, self.M)

    def test_verifies(self) -> None:
        self.assertTrue(sig.verify(self.pp, self.apk, self.M, self.sigma))

    def test_adapts_to_any_multiple(self) -> None:
        M2, sigma2 = sig.adapt(self.pp, self.M, self.sigma, self.pp.curve.random_scalar('rho'))
        self.assertTrue(sig.verify(self.pp, self.apk, M2, sigma2))
        self.assertFalse(sig.verify(self.pp, self.apk, M2, self.sigma))

    def test_does_not_adapt_outside_the_class(self) -> None:
        other = self.message()
        self.assertFalse(sig.verify(self.pp, self.apk, other, self.sigma))
        self.assertFalse(sig.verify(self.pp, self.apk, self.M[:-1] + [other[-1]], self.sigma))
        self.assertFalse(sig.verify(self.pp, self.apk, [a + b for a, b in zip(self.M, other)], self.sigma))

    def test_rejects_another_signers_key(self) -> None:
        _, other_apk = sig.keygen(self.pp, H)
        self.assertFalse(sig.verify(self.pp, other_apk, self.M, self.sigma))

    def test_rejects_the_wrong_length(self) -> None:
        self.assertFalse(sig.verify(self.pp, self.apk, self.M[:-1], self.sigma))

    def test_rejects_an_identity_in_the_message(self) -> None:
        # without this an all-identity vector verifies under any key
        zero = [M_i*0 for M_i in self.M]
        self.assertFalse(sig.verify(self.pp, self.apk, zero, sig.sign(self.pp, self.ask, zero)))
        one_zero = self.M[:-1] + [self.M[-1]*0]
        self.assertFalse(sig.verify(self.pp, self.apk, one_zero, sig.sign(self.pp, self.ask, one_zero)))


if __name__ == "__main__":
    unittest.main()
