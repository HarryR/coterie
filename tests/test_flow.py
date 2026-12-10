# DRAFTv2.md sections 3.1 to 3.5 end to end: every sender, every choice of pinned bits and
# every receiver, then the broadcasts that must be rejected.
# Run from sketch/:  /usr/bin/python3 -m unittest tests.test_flow
import itertools
import unittest
from coterie.common import Policy, secret
from coterie.type3 import G1
from coterie.zipe import (ZIPE_MPK, add2, scale2, vec1, dot2, zipe_setup, zipe_keygen, zipe_encrypt,
                          zipe_decrypt, zipe_key_verify, zipe_mpk_rerand, zipe_mpk_vector, zipe_mpk_from_vector)
from coterie.flow_zipe import (H, H_rho, Mask, ZBlindedKey, agrees, arbitrator_setup, arbitrator_certify,
                               arbitrator_check, associated_data, committed_Y, id_key, member_check,
                               sender_broadcast, subtree_statement, subtree_vector, zkey_blind_check)

NOT_A_SUBTREE = "not a subtree containing the sender"


class Group:
    """One arbitrator, one certified issuer with a key for every id, one uncertified issuer."""
    def __init__(self, l: int) -> None:
        self.l = l
        self.ask, self.apk = arbitrator_setup(l)
        self.msk, self.mpk = zipe_setup(l + 1)
        self.cert = arbitrator_certify(self.ask, self.mpk)
        self.msk_z, self.mpk_z = zipe_setup(l + 1)
        self.members: list[Policy] = list(itertools.product([0, 1], repeat=l))
        self.masks: list[Mask] = list(itertools.product([True, False], repeat=l))
        self.keys = {b: zipe_keygen(self.msk, id_key(b)) for b in self.members}


class EveryBroadcast(unittest.TestCase):
    """4.1: the arbitrator accepts iff the pinned bits are a prefix, a receiver derives the
    point iff they agree with the sender on every pinned bit, and a receiver's own check
    accepts iff both."""

    def every_broadcast(self, l: int) -> None:
        g = Group(l)
        # what a member does on receipt of a key (Issue)
        self.assertTrue(all(zipe_key_verify(g.mpk, key) for key in g.keys.values()))
        for sender in g.members:
            for pinned in g.masks:
                b, w, derived = sender_broadcast(g.mpk, g.cert, g.keys[sender], sender, subtree_vector(sender, pinned))
                is_prefix = all(pinned[i] or not pinned[i + 1] for i in range(l - 1))
                with self.subTest(sender=sender, pinned=pinned):
                    self.assertEqual(arbitrator_check(g.apk, b, w) == "ok", is_prefix)
                    for receiver in g.members:
                        reads = agrees(receiver, sender, pinned)
                        self.assertEqual(zipe_decrypt(g.keys[receiver], b.ct) == derived, reads)
                        expected = "AEAD error" if not reads else "ok" if is_prefix else NOT_A_SUBTREE
                        self.assertEqual(member_check(g.mpk, g.keys[receiver], b, w), expected)

    def test_2_id_bits(self) -> None:
        self.every_broadcast(2)     # 16 broadcasts

    def test_3_id_bits(self) -> None:
        self.every_broadcast(3)     # 64

    def test_4_id_bits(self) -> None:
        self.every_broadcast(4)     # 256


class Rejected(unittest.TestCase):
    g: Group

    @classmethod
    def setUpClass(cls) -> None:
        cls.g = Group(2)

    def setUp(self) -> None:
        g = self.g
        self.me = g.members[0]
        self.other = g.members[-1]
        self.full: Mask = (True,)*g.l

    def test_pinned_to_another_members_bits(self) -> None:
        g = self.g
        b, w, _ = sender_broadcast(g.mpk, g.cert, g.keys[self.me], self.me, subtree_vector(self.other, self.full))
        self.assertEqual(arbitrator_check(g.apk, b, w), NOT_A_SUBTREE)

    def test_g1_commitments_to_another_members_bits(self) -> None:
        # the pinned statements now hold, but the G2 sum, which the pairing check forces to be
        # the sender's own, disagrees
        g = self.g
        b, w, _ = sender_broadcast(g.mpk, g.cert, g.keys[self.me], self.me, subtree_vector(self.other, self.full))
        b.shown.Q = [G1(b_i) + H*t_i for b_i, t_i in zip(self.other, w.opening.t)]
        w.opening.bits = self.other
        self.assertEqual(arbitrator_check(g.apk, b, w), NOT_A_SUBTREE)

    def test_s_is_zero(self) -> None:
        # every statement holds for any claimed target and anyone at all can open it; (V0)
        g = self.g
        b, w, _ = sender_broadcast(g.mpk, g.cert, g.keys[self.me], self.me, subtree_vector(self.me, self.full))
        shown_mpk = zipe_mpk_from_vector(b.mpk)
        b.ct, derived = zipe_encrypt(shown_mpk, subtree_vector(self.me, self.full), 0)
        w.s = 0
        self.assertTrue(subtree_statement(shown_mpk, b, w))
        self.assertTrue(derived.is_identity())
        self.assertEqual(arbitrator_check(g.apk, b, w), "empty ciphertext")

    def test_wrong_constant_coordinate(self) -> None:
        g = self.g
        sender = g.members[1]
        x = subtree_vector(sender, self.full)
        b, w, _ = sender_broadcast(g.mpk, g.cert, g.keys[sender], sender, x[:-1] + [x[-1] + 1])
        self.assertEqual(arbitrator_check(g.apk, b, w), NOT_A_SUBTREE)

    def test_key_from_another_issuer(self) -> None:
        # presented under the certified issuer's public key
        g = self.g
        key = zipe_keygen(g.msk_z, id_key(self.me))
        b, w, _ = sender_broadcast(g.mpk, g.cert, key, self.me, subtree_vector(self.me, self.full))
        self.assertEqual(arbitrator_check(g.apk, b, w), "not a member")

    def test_uncertified_issuer(self) -> None:
        # borrowing the certified issuer's certificate
        g = self.g
        key = zipe_keygen(g.msk_z, id_key(self.me))
        b, w, _ = sender_broadcast(g.mpk_z, g.cert, key, self.me, subtree_vector(self.me, self.full))
        self.assertEqual(arbitrator_check(g.apk, b, w), "issuer not certified")

    def test_blinded_key_altered_after_sealing(self) -> None:
        g = self.g
        b, w, _ = sender_broadcast(g.mpk, g.cert, g.keys[self.me], self.me, subtree_vector(self.me, self.full))
        self.assertEqual(member_check(g.mpk, g.keys[self.me], b, w), "ok")
        b.shown.Q[0] = b.shown.Q[0] + H
        self.assertEqual(member_check(g.mpk, g.keys[self.me], b, w), "AEAD error")

    def test_forged_S(self) -> None:
        # 5.4: the pairing check (V2) alone is satisfiable with no key, so statement (c) is
        # load-bearing. Pick K0' and K1' with known discrete logs, any commitment, and solve
        # for S. The S that comes out contains -T, which the proof of representation rules out.
        l = 2
        _, mpk = zipe_setup(l + 1)
        k0 = [secret('k'), secret('k')]
        k1 = [secret('k'), secret('k')]
        P = [[mpk.A[0]*secret('t'), mpk.A[0]*secret('t')]]
        fake = ZBlindedKey(K0=vec1(k0), K1=vec1(k1), P=P, Q=[H*secret('t') for _ in range(l)], S=mpk.tau*0)
        fake.S = dot2(k1, mpk.A) - mpk.tau - dot2(k0, committed_Y(mpk, fake))
        self.assertTrue(zkey_blind_check(mpk, fake))


class ColludingArbitrator(unittest.TestCase):
    """5.7: the arbitrator certifies a doctored key W_i + [delta_i]U with <delta, y_me> = 0.
    The colluder's real key still verifies against it, they claim "the whole group", and the
    ciphertext is in truth one for the vector delta under the real key."""

    def collude(self, l: int) -> None:
        g = Group(l)
        me = g.members[0]
        delta = [1, -1] + [0]*(l - 1)
        doctored = ZIPE_MPK(A=g.mpk.A, UA=g.mpk.UA, tau=g.mpk.tau,
                            WA=[add2(W, scale2(g.mpk.UA, d_i)) for W, d_i in zip(g.mpk.WA, delta)])
        b, w, derived = sender_broadcast(doctored, arbitrator_certify(g.ask, doctored), g.keys[me], me,
                                         subtree_vector(me, (False,)*l))
        self.assertEqual(arbitrator_check(g.apk, b, w), "ok")
        readers = [m for m in g.members if zipe_decrypt(g.keys[m], b.ct) == derived]
        self.assertTrue(1 < len(readers) < len(g.members))      # not everyone, and not a subtree
        # the members who derive the point reject it themselves
        self.assertEqual({member_check(g.mpk, g.keys[m], b, w) for m in readers}, {"AEAD error"})
        # and also when it is sealed with the associated data an honest member will supply
        real = zipe_mpk_rerand(g.mpk, H_rho(derived))
        b.seal.ad = associated_data(zipe_mpk_vector(real), b.ct, b.shown)
        self.assertEqual({member_check(g.mpk, g.keys[m], b, w) for m in readers}, {NOT_A_SUBTREE})

    def test_2_id_bits(self) -> None:
        self.collude(2)

    def test_3_id_bits(self) -> None:
        self.collude(3)


if __name__ == "__main__":
    unittest.main()
