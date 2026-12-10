# DRAFTv2.md section 2.3: the arbitrator's certificate, signatures on equivalence classes.
# Run from sketch/:  /usr/bin/python3 -m unittest tests.test_spseq
import unittest
from coterie.common import secret
from coterie.type3 import G2
from coterie.spseq import SPSEQ_Msg, spseq_keygen, spseq_sign, spseq_verify, spseq_chgrep

N = 4


def message() -> SPSEQ_Msg:
    return [G2(secret('m')) for _ in range(N)]


class Certificate(unittest.TestCase):
    def setUp(self) -> None:
        self.sk, self.pk = spseq_keygen(N)
        self.M = message()
        self.sig = spseq_sign(self.sk, self.M)

    def test_verifies(self) -> None:
        self.assertTrue(spseq_verify(self.pk, self.M, self.sig))

    def test_adapts_to_any_multiple(self) -> None:
        M2, sig2 = spseq_chgrep(self.M, self.sig, secret('mu'))
        self.assertTrue(spseq_verify(self.pk, M2, sig2))

    def test_does_not_adapt_outside_the_class(self) -> None:
        other = message()
        self.assertFalse(spseq_verify(self.pk, other, self.sig))
        self.assertFalse(spseq_verify(self.pk, self.M[:-1] + [other[-1]], self.sig))
        self.assertFalse(spseq_verify(self.pk, [a + b for a, b in zip(self.M, other)], self.sig))

    def test_rejects_another_signers_key(self) -> None:
        _, other_pk = spseq_keygen(N)
        self.assertFalse(spseq_verify(other_pk, self.M, self.sig))

    def test_rejects_the_wrong_length(self) -> None:
        self.assertFalse(spseq_verify(self.pk, self.M[:-1], self.sig))

    def test_rejects_an_identity_in_the_message(self) -> None:
        # without this an all-identity vector verifies under any key
        zero = [M_i*0 for M_i in self.M]
        self.assertFalse(spseq_verify(self.pk, zero, spseq_sign(self.sk, zero)))
        one_zero = self.M[:-1] + [self.M[-1]*0]
        self.assertFalse(spseq_verify(self.pk, one_zero, spseq_sign(self.sk, one_zero)))


if __name__ == "__main__":
    unittest.main()
