# paper/README.md sections 3.1 to 3.5 end to end: every sender, every choice of pinned bits and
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
from coterie.construction import gauge, scheme
from coterie.hazmat import sig, zipe
from coterie.construction.policy import (DONT_CARE, PINNED_0, PINNED_1, SUBTREE_TABLE, Branch, Id, agrees, counts,
                            encode, encode_pinned, is_prefix, key_vector)
from coterie.construction.proof import (SUBTREE, SUBTREE_OPENED, Opened, Proof, Statement, committed, prove, simulate,
                                        subtree_relations, verify)
from coterie.construction.scheme import statement
from coterie.hazmat.zipe import MPK, add, dot, e, inner, lift, scale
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
        draft = scheme.prepare(pp, g.mpk, g.sigma, g.keys[self.me], encode_pinned(self.other, self.full))
        w = replace(draft.witness, b=self.other)
        Q = tuple(pp.curve.G1*b_i + pp.H*t_i for b_i, t_i in zip(self.other, w.t))
        stmt = replace(draft.stmt, Q=Q)
        beta = replace(draft, stmt=stmt).broadcast(prove(pp, stmt, w, strict=False))
        self.assertEqual(scheme.arb_check_failure(pp, g.apk, beta), "V3")

    def test_s_is_zero(self) -> None:
        # every statement holds for any claimed target and anyone at all can open it; (V0)
        g, pp = self.g, self.pp
        x = encode_pinned(self.me, self.full)
        draft = scheme.prepare(pp, g.mpk, g.sigma, g.keys[self.me], x)
        stmt = replace(draft.stmt, ct=zipe.ciphertext(draft.mpk, x, 0))
        w = replace(draft.witness, s=0)
        self.assertTrue(subtree_relations(pp, stmt, w))
        with self.assertRaises(ValueError):                 # more than one branch of (e) holds
            prove(pp, stmt, w)
        pi = prove(pp, stmt, w, strict=False)
        self.assertTrue(verify(pp, stmt, pi))               # and the proof itself is valid
        beta = replace(draft, stmt=stmt).broadcast(pi)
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

    def test_broadcast_refuses_another_id_length(self) -> None:
        # step 1 of Broadcast: the key, the issuer's key and the depth are all for this suite's l
        sk = scheme.issue(self.pp, self.msk, (0, 1))
        longer = symbolic_params(3)
        mpk3, msk3 = scheme.issuer_setup(longer)
        sk3 = scheme.issue(longer, msk3, (0, 1, 1))
        for mpk, key, depth in [(self.mpk, sk3, 1), (mpk3, sk, 1), (mpk3, sk3, 1), (self.mpk, sk, 3), (self.mpk, sk, -1)]:
            with self.assertRaises(ValueError):
                scheme.broadcast(self.pp, mpk, None, key, depth)

    def test_accept_certificate(self) -> None:
        ask, apk = scheme.arb_setup(self.pp)
        sigma = scheme.certify(self.pp, ask, self.mpk)
        self.assertTrue(scheme.accept_certificate(self.pp, apk, self.mpk, sigma))
        _, other_apk = scheme.arb_setup(self.pp)
        self.assertFalse(scheme.accept_certificate(self.pp, other_apk, self.mpk, sigma))

    def test_a_marked_certificate_survives_adaptation(self) -> None:
        # Why a certificate is checked before it is used. An arbitrator hands out sigma with
        # Y_2 scaled by a mark. It does not verify, but Sig.Adapt scales Y_1 and Y_2 alike, so
        # the mark is readable from every broadcast sent under it.
        cv = self.pp.curve
        ask, apk = scheme.arb_setup(self.pp)
        sigma = scheme.certify(self.pp, ask, self.mpk)
        mark = cv.random_scalar('mark', nonzero=True)
        marked = replace(sigma, Y2=sigma.Y2*mark)
        self.assertFalse(scheme.accept_certificate(self.pp, apk, self.mpk, marked))
        sk = scheme.issue(self.pp, self.msk, (0, 1))
        for _ in range(2):
            beta, _ = scheme.broadcast(self.pp, self.mpk, marked, sk, 1)
            assert beta.sigma is not None
            self.assertEqual(cv.pairing(cv.G1, beta.sigma.Y2), cv.pairing(beta.sigma.Y1, cv.G2)**mark)

    def test_a_mark_in_Z_survives_adaptation(self) -> None:
        # The other pairing equation is needed too. The arbitrator knows phi, so it can hand out
        # Z + [mark * phi]M_1: then e(Y_1', Z') = prod e(X_i, M_i') * e(G_1, M_1')^mark on every
        # broadcast, all of it computable from the broadcast and apk.
        cv = self.pp.curve
        ask, apk = scheme.arb_setup(self.pp)
        M = self.mpk.vector()
        phi = cv.random_scalar('phi', nonzero=True)
        Z = zipe.total(M_i*alpha_i for alpha_i, M_i in zip(ask, M))*phi
        sigma = sig.Signature(Z=Z, Y1=cv.G1*(1/phi), Y2=cv.G2*(1/phi))
        self.assertTrue(scheme.accept_certificate(self.pp, apk, self.mpk, sigma))
        mark = cv.random_scalar('mark', nonzero=True)
        marked = replace(sigma, Z=Z + M[0]*(mark*phi))
        self.assertFalse(scheme.accept_certificate(self.pp, apk, self.mpk, marked))
        sk = scheme.issue(self.pp, self.msk, (0, 1))
        for _ in range(2):
            beta, _ = scheme.broadcast(self.pp, self.mpk, marked, sk, 1)
            assert beta.sigma is not None
            M_ = beta.mpk.vector()
            expected = zipe.product(cv.pairing(X_i, M_i) for X_i, M_i in zip(apk, M_))
            self.assertEqual(cv.pairing(beta.sigma.Y1, beta.sigma.Z), expected * cv.pairing(cv.G1, M_[0])**mark)


class Tag(unittest.TestCase):
    """The sender's proof also covers bytes of the sender's choosing: normally the encrypted
    message. Whoever proved the statement committed to them, and nobody else can swap them."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = pp = symbolic_params(2)
        cls.ask, cls.apk = scheme.arb_setup(pp)
        cls.mpk, cls.msk = scheme.issuer_setup(pp)
        cls.sigma = scheme.certify(pp, cls.ask, cls.mpk)
        cls.sender, cls.reader = scheme.issue(pp, cls.msk, (0, 1)), scheme.issue(pp, cls.msk, (0, 0))

    def test_only_the_bound_bytes_are_accepted(self) -> None:
        pp = self.pp
        beta, key = scheme.broadcast(pp, self.mpk, self.sigma, self.sender, 1, tag=b"message A")
        self.assertEqual(scheme.receive(pp, self.mpk, self.reader, beta, tag=b"message A"), key)
        for other in [b"message B", b"", b"message A "]:
            self.assertEqual(scheme.receive_failure(pp, self.mpk, self.reader, beta, tag=other), "V3")
            self.assertEqual(scheme.arb_check_failure(pp, self.apk, beta, tag=other), "V3")
        self.assertTrue(scheme.arb_check(pp, self.apk, beta, tag=b"message A"))

    def test_nothing_bound_is_the_empty_string(self) -> None:
        pp = self.pp
        beta, key = scheme.broadcast(pp, self.mpk, None, self.sender, 1)
        self.assertEqual(scheme.receive(pp, self.mpk, self.reader, beta), key)
        self.assertEqual(scheme.receive_failure(pp, self.mpk, self.reader, beta, tag=b"x"), "V3")

    def test_binding_a_message_encrypted_under_the_key(self) -> None:
        # the key exists before the proof does, so the proof can cover what was sealed with it
        pp = self.pp
        draft = scheme.prepare(pp, self.mpk, None, self.sender, encode((0, 1), 1))
        sealed = b"sealed under " + draft.key
        beta = draft.finish(pp, tag=sealed)
        self.assertEqual(scheme.receive(pp, self.mpk, self.reader, beta, tag=sealed), draft.key)

    def test_the_stand_in_proof_is_bound_too(self) -> None:
        pp = self.pp
        beta, key = scheme.broadcast(pp, self.mpk, None, self.sender, 1, proofs=SUBTREE_OPENED, tag=b"a")
        self.assertEqual(scheme.receive(pp, self.mpk, self.reader, beta, proofs=SUBTREE_OPENED, tag=b"a"), key)
        self.assertIsNone(scheme.receive(pp, self.mpk, self.reader, beta, proofs=SUBTREE_OPENED, tag=b"b"))


class Gauge(unittest.TestCase):
    """coterie/construction/gauge.py: statements a sender proves about its own broadcast. Each
    verifies exactly when it is true, for every depth and level at three id bits."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.l = 3
        cls.pp = pp = symbolic_params(cls.l)
        cls.mpk, msk = scheme.issuer_setup(pp)
        cls.sender = (1, 0, 1)
        cls.sk = scheme.issue(pp, msk, cls.sender)

    def test_reach(self) -> None:
        pp, l, sender = self.pp, self.l, self.sender
        for j in range(l + 1):
            draft = scheme.prepare(pp, self.mpk, None, self.sk, encode(sender, j))
            stmt, w = draft.stmt, draft.witness
            for k in range(1, l + 1):
                with self.subTest(depth=j, no_wider_than=k):
                    proof = gauge.prove_no_wider(pp, stmt, w, k)
                    self.assertEqual(gauge.verify_no_wider(pp, stmt, sender[k - 1], k, proof), j >= k)
                    self.assertFalse(gauge.verify_no_wider(pp, stmt, 1 - sender[k - 1], k, proof))
            for k in range(l):
                with self.subTest(depth=j, at_least_as_wide_as=k):
                    proof = gauge.prove_at_least_as_wide(pp, stmt, w, k)
                    self.assertEqual(gauge.verify_at_least_as_wide(pp, stmt, k, proof), j <= k)

    def test_origin(self) -> None:
        pp, cv = self.pp, self.pp.curve
        draft = scheme.prepare(pp, self.mpk, None, self.sk, encode(self.sender, 0))     # to everyone
        openings = {}
        for k in range(1, self.l + 1):
            bits, T = openings[k] = gauge.open_origin(pp, draft.witness, k)
            self.assertEqual(bits, self.sender[:k])
            self.assertTrue(gauge.verify_origin(pp, draft.stmt, bits, T))
            for i in range(k):                                      # no other prefix of that length
                wrong = bits[:i] + (1 - bits[i],) + bits[i + 1:]
                self.assertFalse(gauge.verify_origin(pp, draft.stmt, wrong, T))
            self.assertFalse(gauge.verify_origin(pp, draft.stmt, bits, T + 1))
        # one scalar per level: a longer opening does not shorten, and a shorter does not extend
        bits, T = openings[self.l]
        self.assertFalse(gauge.verify_origin(pp, draft.stmt, bits[:-1], T))
        self.assertFalse(gauge.verify_origin(pp, draft.stmt, bits, openings[self.l - 1][1]))
        self.assertFalse(gauge.verify_origin(pp, draft.stmt, (), T))
        self.assertFalse(gauge.verify_origin(pp, draft.stmt, bits + (0,), T))
        self.assertFalse(gauge.verify_origin(pp, draft.stmt, (2,) + bits[1:], T))
        short = replace(draft.stmt, Q=draft.stmt.Q[:2])             # a statement with commitments missing
        self.assertFalse(gauge.verify_origin(pp, short, *openings[2]))
        # the scalar is the weighted sum of the per-bit openings, first bit heaviest
        w, k = draft.witness, self.l
        self.assertTrue(cv.is_zero(T - sum(t_i*2**(k - 1 - i) for i, t_i in enumerate(w.t[:k]))))

    def test_a_proof_does_not_move_to_another_broadcast(self) -> None:
        pp = self.pp
        a = scheme.prepare(pp, self.mpk, None, self.sk, encode(self.sender, 2))
        b = scheme.prepare(pp, self.mpk, None, self.sk, encode(self.sender, 2))
        proof = gauge.prove_no_wider(pp, a.stmt, a.witness, 2)
        self.assertTrue(gauge.verify_no_wider(pp, a.stmt, self.sender[1], 2, proof))
        self.assertFalse(gauge.verify_no_wider(pp, b.stmt, self.sender[1], 2, proof))


class SenderProof(unittest.TestCase):
    """2.6 and the transcript appendix: the proof that travels in a broadcast."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = pp = symbolic_params(3)
        cls.g = g = Group(pp)
        cls.draft = scheme.prepare(pp, g.mpk, g.sigma, g.keys[(0, 1, 1)], encode((0, 1, 1), 2))
        cls.pi = prove(pp, cls.draft.stmt, cls.draft.witness)

    def test_size_and_no_witness(self) -> None:
        l = self.pp.l
        self.assertEqual(self.pi.field_elements(), 9*l + 8)
        self.assertEqual((len(self.pi.common), len(self.pi.bits)), (2*l + 7, l))
        self.assertFalse(hasattr(self.pi, 'witness'))

    def test_verifies_and_is_bound_to_the_statement(self) -> None:
        pp, stmt, pi = self.pp, self.draft.stmt, self.pi
        self.assertTrue(verify(pp, stmt, pi))
        # another public key of the same class: what a member with another issuer would check against
        self.assertFalse(verify(pp, replace(stmt, pk=stmt.pk.scaled(pp.curve.random_scalar('rho'))), pi))
        other = scheme.prepare(pp, self.g.mpk, self.g.sigma, self.g.keys[(0, 1, 1)], encode((0, 1, 1), 2))
        self.assertFalse(verify(pp, replace(stmt, ct=other.stmt.ct), pi))
        self.assertFalse(verify(pp, replace(stmt, Q=other.stmt.Q), pi))

    def test_any_single_change_is_rejected(self) -> None:
        pp, stmt, pi = self.pp, self.draft.stmt, self.pi
        e_ = pp.curve.random_scalar('e')
        bit = pi.bits[0]
        changed = [
            replace(pi, c=pi.c + e_),
            replace(pi, common=(pi.common[0] + e_, *pi.common[1:])),
            replace(pi, common=(*pi.common[:-1], pi.common[-1] + e_)),
            replace(pi, bits=(replace(bit, d1=bit.d1 + e_), *pi.bits[1:])),
            replace(pi, bits=(replace(bit, d2=bit.d2 + e_), *pi.bits[1:])),
            replace(pi, bits=(replace(bit, z=((bit.z[0][0] + e_, bit.z[0][1]), bit.z[1], bit.z[2])), *pi.bits[1:])),
            replace(pi, bits=(replace(bit, z=(bit.z[0], bit.z[1], (bit.z[2][0] + e_,))), *pi.bits[1:])),
        ]
        for i, bad in enumerate(changed):
            self.assertFalse(verify(pp, stmt, bad), i)

    def test_zero_challenge(self) -> None:
        # the root challenge ranges over the whole field, zero included
        pp, stmt = self.pp, self.draft.stmt
        zero = lambda pp, stmt, commitments: 0
        pi = prove(pp, stmt, self.draft.witness, hash=zero)
        self.assertEqual(pi.c, 0)
        self.assertTrue(verify(pp, stmt, pi, hash=zero))
        self.assertFalse(verify(pp, stmt, pi))

    def test_refuses_a_false_statement_when_strict(self) -> None:
        pp, g = self.pp, self.g
        draft = scheme.prepare(pp, g.mpk, g.sigma, g.keys[(0, 1, 1)], encode_pinned((0, 1, 1), (False, True, False)))
        with self.assertRaises(ValueError):
            prove(pp, draft.stmt, draft.witness)
        self.assertFalse(verify(pp, draft.stmt, prove(pp, draft.stmt, draft.witness, strict=False)))

    def test_simulated_with_the_hash_programmed(self) -> None:
        # no witness: zero knowledge rests on this. It verifies only under the programmed hash
        pp, stmt = self.pp, self.draft.stmt
        pi, first_messages = simulate(pp, stmt)
        def programmed(pp, st, commitments):
            return pi.c if st == stmt and list(commitments) == first_messages else pp.curve.random_scalar('c')
        self.assertTrue(verify(pp, stmt, pi, hash=programmed))
        self.assertFalse(verify(pp, stmt, pi))

    def test_an_opened_witness_is_not_a_proof(self) -> None:
        pp, stmt, w = self.pp, self.draft.stmt, self.draft.witness
        self.assertTrue(subtree_relations(pp, stmt, w))
        self.assertFalse(verify(pp, stmt, Opened(witness=w)))
        self.assertFalse(SUBTREE.verify(pp, stmt, SUBTREE_OPENED.prove(pp, stmt, w)))
        self.assertTrue(SUBTREE_OPENED.verify(pp, stmt, SUBTREE_OPENED.prove(pp, stmt, w)))
        self.assertFalse(SUBTREE_OPENED.verify(pp, stmt, self.pi))


class MemberForm(unittest.TestCase):
    """3.5, 3.6: Receive reads only A_1' and the fields outside mpk' and sigma'."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.pp = pp = symbolic_params(2)
        cls.g = Group(pp)

    def test_receive_on_the_member_form(self) -> None:
        pp, g = self.pp, self.g
        beta, key = scheme.broadcast(pp, g.mpk, g.sigma, g.keys[(0, 1)], 1)
        delivery = beta.for_members()
        self.assertFalse(hasattr(delivery, 'sigma') or hasattr(delivery, 'mpk'))
        for member, sk in g.keys.items():
            self.assertEqual(scheme.receive(pp, g.mpk, sk, delivery), scheme.receive(pp, g.mpk, sk, beta))
            self.assertEqual(scheme.receive(pp, g.mpk, sk, delivery), key if member[0] == 0 else None)

    def test_no_arbitrator(self) -> None:
        # sender to members directly: no certificate anywhere
        pp, g = self.pp, self.g
        beta, key = scheme.broadcast(pp, g.mpk, None, g.keys[(1, 0)], 2)
        self.assertIsNone(beta.sigma)
        self.assertEqual(scheme.arb_check_failure(pp, g.apk, beta), "V1")
        delivery = beta.for_members()
        self.assertEqual([scheme.receive(pp, g.mpk, sk, delivery) for sk in g.keys.values()], [None, None, key, None])

    def test_cost_of_receive(self) -> None:
        # the paper's count: one multiplication of A_1 per broadcast, hit or miss, and one
        # encoding of the derived point
        from coterie.hazmat.curve.symbolic import G2Element, SymbolicCurve
        from coterie.hazmat.params import params
        encodings = []
        class Counting(SymbolicCurve):
            @classmethod
            def encode(cls, element):
                encodings.append(type(element).__name__)
                return super().encode(element)
        pp = params(Counting(), 2)
        g = Group(pp)
        encodings.clear()
        beta, key = scheme.broadcast(pp, g.mpk, g.sigma, g.keys[(0, 1)], 1)
        self.assertEqual(encodings.count('GTElement'), 1)               # sending: K once, for both hashes
        delivery = beta.for_members()
        A1 = g.mpk.A[0]
        multiplied = []
        original = G2Element.__mul__
        def counting(self, other):
            if self is A1:
                multiplied.append(other)
            return original(self, other)
        for member, expected in (((0, 0), key), ((1, 1), None)):        # a hit, then a miss
            encodings.clear(); multiplied.clear()
            G2Element.__mul__ = counting                                # type: ignore[method-assign]
            try:
                self.assertEqual(scheme.receive(pp, g.mpk, g.keys[member], delivery), expected)
            finally:
                G2Element.__mul__ = original                            # type: ignore[method-assign]
            self.assertEqual(len(multiplied), 1, member)
            self.assertEqual(encodings.count('GTElement'), 1, member)


class Suite(unittest.TestCase):
    """Every hash is domain-separated by the suite: version, curve, policy and id length."""

    def test_suite_id(self) -> None:
        self.assertEqual(symbolic_params(3).suite, b"coterie/v0/symbolic/subtree/l=3")
        self.assertEqual(symbolic_params(3).label(b"H_rho"), b"coterie/v0/symbolic/subtree/l=3/H_rho")

    def test_another_id_length_is_another_domain(self) -> None:
        # one curve object, so the two share every oracle and differ only by the suite
        from coterie.hazmat.hashes import h_rho, kdf
        from coterie.hazmat.params import params
        cv = symbolic_params(2).curve
        pp2, pp3 = params(cv, 2), params(cv, 3)
        self.assertNotEqual(pp2.H, pp3.H)
        K = cv.pairing(cv.G1, cv.G2)**cv.random_scalar('z')
        self.assertNotEqual(h_rho(pp2, K), h_rho(pp3, K))
        self.assertNotEqual(kdf(pp2, K), kdf(pp3, K))
        self.assertEqual(h_rho(pp2, K), h_rho(params(cv, 2), K))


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
        draft = scheme.prepare(pp, cls.g.mpk, cls.g.sigma, cls.g.keys[me], encode(me, pp.l), z=z)
        cls.beta = draft.broadcast(SUBTREE.prove(pp, draft.stmt, draft.witness))
        cls.K = zipe.derived_point(pp, cls.g.mpk, z)
        cls.hint = scale(draft.mpk.U, draft.witness.s)      # [s]U': the sender knows s, nobody else does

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
