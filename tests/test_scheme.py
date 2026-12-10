# DRAFTv2.md sections 3.1 to 3.5 end to end: every sender, every choice of pinned bits and
# every receiver, then the broadcasts that must be rejected.
#
# Verdicts are the step of the draft that rejects: "V1" the issuer is not certified, "V0" the
# ciphertext is empty, "V2" the sender is not a member, "V3" the statements fail (not a subtree
# containing the sender), "miss" the broadcast is not for this member.
# Run from sketch/:  make test
import itertools
import unittest
from dataclasses import replace
from typing import cast
from coterie import scheme, zipe
from coterie.policy import (DONT_CARE, PINNED_0, PINNED_1, SUBTREE_TABLE, Branch, Id, agrees, counts,
                            encode, encode_pinned, is_prefix, key_vector)
from coterie.proof import Proof, Statement, committed, verify
from coterie.scheme import statement
from coterie.zipe import MPK, add, dot, e, inner, lift, scale
from tests.support import Group, symbolic_params


class EveryBroadcast(unittest.TestCase):
    """4.1: the arbitrator accepts iff the pinned bits are a prefix, a receiver derives the
    point iff they agree with the sender on every pinned bit, and a receiver outputs the
    sender's key iff both."""

    def every_broadcast(self, l: int) -> None:
        pp = symbolic_params(l)
        g = Group(pp)
        # what a member does on receipt of a key (AcceptKey)
        self.assertTrue(all(scheme.accept_key(pp, g.mpk, key, b) for b, key in g.keys.items()))
        for sender in g.members:
            for pinned in g.masks:
                z = pp.curve.random_scalar('z')
                beta, key = scheme.broadcast_vector(pp, g.mpk, g.sigma, g.keys[sender], encode_pinned(sender, pinned), z=z)
                K = zipe.derived_point(pp, g.mpk, z)
                with self.subTest(sender=sender, pinned=pinned):
                    self.assertEqual(scheme.arb_check(pp, g.apk, beta), is_prefix(pinned))
                    for receiver in g.members:
                        reads = agrees(receiver, sender, pinned)
                        self.assertEqual(zipe.dec(pp, g.keys[receiver], beta.ct) == K, reads)
                        expected = "miss" if not reads else None if is_prefix(pinned) else "V3"
                        self.assertEqual(scheme.receive_failure(pp, g.mpk, g.keys[receiver], beta), expected)
                        self.assertEqual(scheme.receive(pp, g.mpk, g.keys[receiver], beta), key if expected is None else None)

    def test_2_id_bits(self) -> None:
        self.every_broadcast(2)     # 16 broadcasts

    def test_3_id_bits(self) -> None:
        self.every_broadcast(3)     # 64

    def test_4_id_bits(self) -> None:
        self.every_broadcast(4)     # 256

    def test_broadcast_as_the_draft_writes_it(self) -> None:
        # Broadcast(mpk, sigma, sk, j) and Receive(mpk, sk, beta), at every depth
        pp = symbolic_params(3)
        g = Group(pp)
        sender = (0, 1, 1)
        for j in range(pp.l + 1):
            beta, key = scheme.broadcast(pp, g.mpk, g.sigma, g.keys[sender], j)
            self.assertTrue(scheme.arb_check(pp, g.apk, beta))
            for receiver in g.members:
                expected = key if receiver[:j] == sender[:j] else None
                self.assertEqual(scheme.receive(pp, g.mpk, g.keys[receiver], beta), expected)


class Rejected(unittest.TestCase):
    g: Group

    @classmethod
    def setUpClass(cls) -> None:
        cls.g = Group(symbolic_params(2))

    def setUp(self) -> None:
        g = self.g
        self.pp = g.pp
        self.me = g.members[0]
        self.other = g.members[-1]
        self.full = (True,)*g.l

    def send(self, mpk: MPK, sigma, key, x) -> scheme.Broadcast:
        return scheme.broadcast_vector(self.pp, mpk, sigma, key, x)[0]

    def test_pinned_to_another_members_bits(self) -> None:
        g = self.g
        beta = self.send(g.mpk, g.sigma, g.keys[self.me], encode_pinned(self.other, self.full))
        self.assertEqual(scheme.arb_check_failure(self.pp, g.apk, beta), "V3")

    def test_g1_commitments_to_another_members_bits(self) -> None:
        # the pinned statements now hold, but the G2 sum, which (V2) forces to be the
        # sender's own, disagrees
        g, pp = self.g, self.pp
        beta = self.send(g.mpk, g.sigma, g.keys[self.me], encode_pinned(self.other, self.full))
        w = beta.pi.witness
        Q = tuple(pp.curve.G1*b_i + pp.H*t_i for b_i, t_i in zip(self.other, w.t))
        beta = replace(beta, Q=Q, pi=Proof(replace(w, b=self.other)))
        self.assertEqual(scheme.arb_check_failure(pp, g.apk, beta), "V3")

    def test_s_is_zero(self) -> None:
        # every statement holds for any claimed target and anyone at all can open it; (V0)
        g, pp = self.g, self.pp
        x = encode_pinned(self.me, self.full)
        beta = self.send(g.mpk, g.sigma, g.keys[self.me], x)
        beta = replace(beta, ct=zipe.ciphertext(beta.mpk, x, 0), pi=Proof(replace(beta.pi.witness, s=0)))
        self.assertTrue(verify(pp, statement(beta.mpk, beta), beta.pi))
        self.assertTrue(zipe.derived_point(pp, beta.mpk, 0).is_identity())
        self.assertEqual(scheme.arb_check_failure(pp, g.apk, beta), "V0")

    def test_wrong_constant_coordinate(self) -> None:
        g = self.g
        sender = g.members[1]
        x = encode_pinned(sender, self.full)
        beta = self.send(g.mpk, g.sigma, g.keys[sender], (*x[:-1], x[-1] + 1))
        self.assertEqual(scheme.arb_check_failure(self.pp, g.apk, beta), "V3")

    def test_key_from_another_issuer(self) -> None:
        # presented under the certified issuer's public key
        g = self.g
        key = scheme.issue(self.pp, g.msk_z, self.me)
        beta = self.send(g.mpk, g.sigma, key, encode_pinned(self.me, self.full))
        self.assertEqual(scheme.arb_check_failure(self.pp, g.apk, beta), "V2")

    def test_uncertified_issuer(self) -> None:
        # borrowing the certified issuer's certificate
        g = self.g
        key = scheme.issue(self.pp, g.msk_z, self.me)
        beta = self.send(g.mpk_z, g.sigma, key, encode_pinned(self.me, self.full))
        self.assertEqual(scheme.arb_check_failure(self.pp, g.apk, beta), "V1")

    def test_blinded_key_altered_in_transit(self) -> None:
        # the proof's statement covers the blinded key, so a member's own Check notices
        g, pp = self.g, self.pp
        beta = self.send(g.mpk, g.sigma, g.keys[self.me], encode_pinned(self.me, self.full))
        self.assertIsNone(scheme.receive_failure(pp, g.mpk, g.keys[self.me], beta))
        altered = replace(beta, Q=(beta.Q[0] + pp.H, *beta.Q[1:]))
        self.assertEqual(scheme.receive_failure(pp, g.mpk, g.keys[self.me], altered), "V3")

    def test_A1_altered_in_transit(self) -> None:
        # A_1' is the one element of mpk' a member reads, and only to decide "is this for me".
        # Altering it turns a hit into a miss, which dropping the broadcast would also do
        g, pp = self.g, self.pp
        beta = self.send(g.mpk, g.sigma, g.keys[self.me], encode_pinned(self.me, self.full))
        altered = replace(beta, mpk=replace(beta.mpk, A=(beta.mpk.A[0]*2, beta.mpk.A[1])))
        self.assertEqual(scheme.receive_failure(pp, g.mpk, g.keys[self.me], altered), "miss")

    def test_forged_S(self) -> None:
        # 5.4: (V2) alone is satisfiable with no key, so statement (c) is load-bearing. Pick K0'
        # and K1' with known discrete logs, any commitment, and solve for S. The S that comes
        # out contains -T, which the proof of representation rules out.
        g, pp = self.g, self.pp
        cv = pp.curve
        k0 = (cv.random_scalar('k'), cv.random_scalar('k'))
        k1 = (cv.random_scalar('k'), cv.random_scalar('k'))
        P = ((g.mpk.A[0]*cv.random_scalar('t'), g.mpk.A[0]*cv.random_scalar('t')),)
        Q = tuple(pp.H*cv.random_scalar('t') for _ in range(g.l))
        ct, _ = zipe.enc(pp, g.mpk, encode(self.me, 0))
        fake = Statement(pk=g.mpk, ct=ct, K0=lift(cv.G1, k0), K1=lift(cv.G1, k1), P=P, Q=Q, S=g.mpk.T*0)
        fake = replace(fake, S=dot(k1, g.mpk.A) - g.mpk.T - dot(k0, committed(fake)))
        self.assertTrue(scheme.v2(pp, fake))


class ColludingArbitrator(unittest.TestCase):
    """5.7: the arbitrator certifies a doctored key W_i + [delta_i]U with <delta, y_me> = 0.
    The colluder's real key still verifies against it, they claim "the whole group", and the
    ciphertext is in truth one for the vector delta under the real key."""

    def collude(self, l: int) -> None:
        pp = symbolic_params(l)
        g = Group(pp)
        me = g.members[0]
        delta = [1, -1] + [0]*(l - 1)
        doctored = replace(g.mpk, W=tuple(add(W_i, scale(g.mpk.U, d_i)) for W_i, d_i in zip(g.mpk.W, delta)))
        z = pp.curve.random_scalar('z')
        beta, _ = scheme.broadcast_vector(pp, doctored, scheme.certify(pp, g.ask, doctored), g.keys[me],
                                          encode(me, 0), z=z)
        K = zipe.derived_point(pp, doctored, z)
        self.assertTrue(scheme.arb_check(pp, g.apk, beta))
        readers = [m for m in g.members if zipe.dec(pp, g.keys[m], beta.ct) == K]
        self.assertTrue(1 < len(readers) < len(g.members))      # not everyone, and not a subtree
        # The doctored key has the issuer's own A, so for those members the broadcast looks
        # like one for them. Their Check, against their own [rho]mpk, refuses it: every
        # statement was proved over the doctored key
        self.assertEqual({scheme.receive_failure(pp, g.mpk, g.keys[m], beta) for m in readers}, {"V3"})
        others = [m for m in g.members if m not in readers]
        self.assertEqual({scheme.receive_failure(pp, g.mpk, g.keys[m], beta) for m in others}, {"miss"})

    def test_2_id_bits(self) -> None:
        self.collude(2)

    def test_3_id_bits(self) -> None:
        self.collude(3)


class Issuance(unittest.TestCase):
    """3.1: the issuer only issues bit vectors, and a member only accepts a key for their own id."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = symbolic_params(2)
        cls.mpk, cls.msk = scheme.issuer_setup(cls.pp)

    def test_issuer_refuses_an_id_that_is_not_bits(self) -> None:
        not_bits = (0, self.pp.curve.random_scalar('b'))        # deliberately not an Id
        for bad in [(0, 2), (-1, 1), cast(Id, not_bits), (0, 1, 1), (0,)]:
            with self.assertRaises(ValueError):
                scheme.issue(self.pp, self.msk, bad)

    def test_member_accepts_their_own_key(self) -> None:
        self.assertTrue(scheme.accept_key(self.pp, self.mpk, scheme.issue(self.pp, self.msk, (0, 1)), (0, 1)))

    def test_member_rejects_a_key_for_another_id(self) -> None:
        # a valid key, so KeyVerify alone accepts it
        key = scheme.issue(self.pp, self.msk, (1, 1))
        self.assertTrue(zipe.key_verify(self.pp, self.mpk, key))
        self.assertFalse(scheme.accept_key(self.pp, self.mpk, key, (0, 1)))

    def test_member_rejects_a_key_from_another_issuer(self) -> None:
        _, other_msk = scheme.issuer_setup(self.pp)
        self.assertFalse(scheme.accept_key(self.pp, self.mpk, scheme.issue(self.pp, other_msk, (0, 1)), (0, 1)))


class CountingTable(unittest.TestCase):
    """4.1, the counting lemma: <x, y'> is a sum of table entries, each 0 or 1."""

    def test_subtree_table_counts(self) -> None:
        self.assertTrue(counts(SUBTREE_TABLE))

    def test_a_wrong_sign_or_a_missing_share_does_not_count(self) -> None:
        # pinned to 1 without its share of the constant goes negative for a receiver bit of 1
        self.assertFalse(counts([Branch("pinned 1, no share", coefficient=-1, share=0)]))
        self.assertFalse(counts([Branch("free coefficient", coefficient=2, share=0)]))

    def test_inner_product_is_the_sum_of_the_table(self) -> None:
        l = 3
        members: list[Id] = list(itertools.product([0, 1], repeat=l))
        for sender in members:
            for pinned in itertools.product([True, False], repeat=l):
                x = encode_pinned(sender, pinned)
                branches = [(PINNED_1 if b_i else PINNED_0) if p_i else DONT_CARE for b_i, p_i in zip(sender, pinned)]
                self.assertEqual(x[:-1], tuple(branch.coefficient for branch in branches))
                self.assertEqual(x[-1], sum(branch.share for branch in branches))
                for receiver in members:
                    count = sum(branch.contributes(bit) for branch, bit in zip(branches, receiver))
                    self.assertEqual(inner(x, key_vector(receiver)), count)
                    self.assertEqual(count == 0, agrees(receiver, sender, pinned))


class NonBitKey(unittest.TestCase):
    """What a key outside the issuer's assumption would do. Made with KeyGen directly, which an
    honest issuer never does."""

    def test_no_extra_targets(self) -> None:
        # pinned positions force the committed value to be 0 or 1 and (d) fixes the constant, so
        # every accepted target is still a prefix of the bits the key does have
        pp = symbolic_params(2)
        g = Group(pp)
        key = zipe.keygen(pp, g.msk, key_vector((0, 5)))
        accepted = []
        for x in itertools.product([-1, 0, 1], [-1, 0, 1], [0, 1, 2]):
            beta, _ = scheme.broadcast_vector(pp, g.mpk, g.sigma, key, x)
            if scheme.arb_check(pp, g.apk, beta):
                accepted.append(x)
        self.assertEqual(accepted, [(0, 0, 0), (1, 0, 0)])      # everyone, or "first bit is 0"

    def test_extra_reading_power(self) -> None:
        # this one key reads the broadcasts addressed to 000 alone, to 101 alone and to 110 alone
        pp = symbolic_params(3)
        mpk, msk = scheme.issuer_setup(pp)
        key = zipe.keygen(pp, msk, [2, -1, -1, 1])
        readable = []
        for member in itertools.product([0, 1], repeat=pp.l):
            ct, K = zipe.enc(pp, mpk, encode(member, pp.l))
            if zipe.dec(pp, key, ct) == K:
                readable.append(member)
        self.assertEqual(readable, [(0, 0, 0), (1, 0, 1), (1, 1, 0)])


class OutOfBandHint(unittest.TestCase):
    """5.10: a receiver at Hamming distance t gets K^ = K * E^(-t), E = e(K0, [s]U'). Nobody but
    the sender knows [s]U'. If the sender publishes it, every member of the issuer opens the
    broadcast, each with their own K0."""

    @classmethod
    def setUpClass(cls) -> None:
        pp = symbolic_params(3)
        cls.pp, cls.g = pp, Group(pp)
        me = cls.g.members[0]                                   # 000
        z = pp.curve.random_scalar('z')
        cls.beta, _ = scheme.broadcast_vector(pp, cls.g.mpk, cls.g.sigma, cls.g.keys[me], encode(me, pp.l), z=z)
        cls.K = zipe.derived_point(pp, cls.g.mpk, z)
        cls.hint = scale(cls.beta.mpk.U, cls.beta.pi.witness.s)     # [s]U'

    def test_hint_opens_at_every_distance(self) -> None:
        pp, g = self.pp, self.g
        for member in g.members:
            t = sum(member)                                     # distance from 000
            K_hat = zipe.dec(pp, g.keys[member], self.beta.ct)
            E = e(pp, g.keys[member].K0, self.hint)
            with self.subTest(member=member):
                self.assertEqual(K_hat == self.K, t == 0)       # without the hint, only the target
                self.assertEqual([j for j in range(g.l + 1) if K_hat * E**j == self.K], [t])

    def test_another_members_key_does_not_help(self) -> None:
        pp, g = self.pp, self.g
        K_hat = zipe.dec(pp, g.keys[(0, 1, 1)], self.beta.ct)
        E_other = e(pp, g.keys[(1, 1, 1)].K0, self.hint)
        self.assertFalse(any(K_hat * E_other**j == self.K for j in range(g.l + 1)))


if __name__ == "__main__":
    unittest.main()
