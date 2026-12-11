# The suite layer: named instantiations working on bytes. Encodings, validation of what is
# read back, send and receive on bytes, and the stored sender-to-recipient test vectors.
# Run from sketch/:  make test
import importlib.util
import json
import unittest
from dataclasses import replace

if importlib.util.find_spec("py_ecc") is None:          # the real curves are an optional dependency
    raise unittest.SkipTest("py_ecc is not installed")

from coterie import suite as suites
from coterie.construction import scheme
from coterie.hazmat.curve.bn254 import BN254, G2 as BN254G2, _fq2_sqrt, p as bn254_p
from coterie.suite import Malformed, Rejected
from py_ecc import optimized_bn128 as bn
from py_ecc.fields import optimized_bn128_FQ2 as FQ2
from tests import make_vectors


class Codec(unittest.TestCase):
    """BN254, two id bits: every object that crosses a wire, there and back."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.su = su = suites.bn254(2)
        pp = su.pp
        cls.ask, cls.apk = scheme.arb_setup(pp)
        cls.mpk, cls.msk = scheme.issuer_setup(pp)
        cls.sigma = scheme.certify(pp, cls.ask, cls.mpk)
        cls.keys = {b: scheme.issue(pp, cls.msk, b) for b in [(0, 0), (0, 1), (1, 0)]}
        cls.beta, cls.key = scheme.broadcast(pp, cls.mpk, cls.sigma, cls.keys[(0, 1)], 1)
        cls.broadcast = su.encode_broadcast(cls.beta)
        cls.delivery = su.strip(cls.broadcast)

    def test_name(self) -> None:
        self.assertEqual(self.su.name, "coterie/v0/bn254/subtree/l=2")

    def test_round_trips(self) -> None:
        su = self.su
        self.assertEqual(su.decode_public_key(su.encode_public_key(self.mpk)), self.mpk)
        self.assertEqual(su.decode_certificate(su.encode_certificate(self.sigma)), self.sigma)
        self.assertEqual(su.decode_arbitrator_key(su.encode_arbitrator_key(self.apk)), self.apk)
        for sk in self.keys.values():
            self.assertEqual(su.decode_member_key(su.encode_member_key(sk)), sk)
        self.assertEqual(su.decode_broadcast(self.broadcast), self.beta)
        self.assertEqual(su.decode_delivery(self.delivery), self.beta.for_members())

    def test_sizes(self) -> None:
        # with the proof: 576l + 1440 to an arbitrator and 448l + 896 to a member, on BN254
        su, l = self.su, self.su.pp.l
        self.assertEqual((len(self.broadcast), su.broadcast_size), (576*l + 1440,)*2)
        self.assertEqual((len(self.delivery), su.delivery_size), (448*l + 896,)*2)
        self.assertEqual(su.proof_size, 288*l + 256)
        self.assertEqual(len(su.encode_public_key(self.mpk)), su.public_key_size)
        self.assertEqual(len(su.encode_member_key(self.keys[(0, 0)])), su.member_key_size)

    def test_strip_is_a_slice(self) -> None:
        su = self.su
        self.assertEqual(self.delivery, su.encode_delivery(self.beta.for_members()))
        self.assertEqual(self.delivery[:64], self.broadcast[:64])                   # A_1'
        self.assertTrue(self.broadcast.endswith(self.delivery[64:]))

    def test_wrong_lengths(self) -> None:
        su = self.su
        for decode, data in [(su.decode_public_key, su.encode_public_key(self.mpk)), (su.decode_delivery, self.delivery),
                             (su.decode_broadcast, self.broadcast), (su.decode_member_key, su.encode_member_key(self.keys[(0, 0)]))]:
            with self.assertRaises(Malformed):
                decode(data[:-1])
            with self.assertRaises(Malformed):
                decode(data + b"\x00")

    def test_an_encoder_refuses_another_id_length(self) -> None:
        # The bytes carry no length. A two-bit key for 10 packed by a three-bit suite would be
        # read back by it as 010, with the same key points
        longer = suites.bn254(3)
        for encode in [lambda: longer.encode_member_key(self.keys[(1, 0)]), lambda: longer.encode_public_key(self.mpk),
                       lambda: longer.encode_arbitrator_key(self.apk), lambda: longer.encode_broadcast(self.beta),
                       lambda: longer.encode_delivery(self.beta.for_members())]:
            with self.assertRaises(ValueError):
                encode()

    def test_identity_in_a_public_key(self) -> None:
        su = self.su
        doctored = replace(self.mpk, T=self.mpk.T*0)
        with self.assertRaises(Malformed):
            su.decode_public_key(su.encode_public_key(doctored))

    def test_scalar_out_of_range(self) -> None:
        # the proof's last scalar replaced by the group order: not canonical
        from coterie.hazmat.curve.bn254 import q
        bad = self.delivery[:-32] + q.to_bytes(32, 'little')
        with self.assertRaises(Malformed):
            self.su.decode_delivery(bad)

    def test_point_outside_the_group(self) -> None:
        # a point on the twist that does not have order q, put where the ciphertext's first element is
        x = 1
        while True:
            xx = FQ2([x, 1])
            rhs = xx*xx*xx + bn.b2
            root = _fq2_sqrt(int(rhs.coeffs[0]), int(rhs.coeffs[1]))
            if root is not None:
                point = (xx, FQ2(list(root)), FQ2.one())
                if not bn.is_inf(bn.multiply(point, bn.curve_order)):
                    break
            x += 1
        self.assertTrue(bn.is_on_curve(point, bn.b2))
        encoded = BN254.encode(BN254G2(point))
        with self.assertRaises(ValueError):
            BN254.decode_g2(encoded)
        bad = self.delivery[:64] + encoded + self.delivery[128:]
        with self.assertRaises(Malformed):
            self.su.decode_delivery(bad)
        self.assertEqual(self.su.receive_failure(self.mpk, self.keys[(0, 0)], bad), "malformed")

    def test_x_not_on_the_curve_or_out_of_range(self) -> None:
        with self.assertRaises(ValueError):
            BN254.decode_g1(bn254_p.to_bytes(32, 'little'))                         # x = p
        off = next(x for x in range(1, 50) if pow((x**3 + 3) % bn254_p, (bn254_p - 1)//2, bn254_p) != 1)
        with self.assertRaises(ValueError):
            BN254.decode_g1(off.to_bytes(32, 'little'))
        with self.assertRaises(ValueError):
            BN254.decode_g1(b"\x01" + bytes(30) + bytes([0x40]))                    # identity flag with other bits set
        with self.assertRaises(ValueError):
            BN254.decode_g1(BN254.encode(BN254().G1)[:31] + bytes([0xc0]))            # both flags


class OnBytes(unittest.TestCase):
    """Send, relay, arbitrate and receive, with nothing but bytes between the parties."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.su = su = suites.bn254(2)
        pp = su.pp
        cls.ask, cls.apk = scheme.arb_setup(pp)
        cls.mpk, cls.msk = scheme.issuer_setup(pp)
        cls.sigma = scheme.certify(pp, cls.ask, cls.mpk)
        # what each party holds is what was decoded from bytes
        cls.public = su.decode_public_key(su.encode_public_key(cls.mpk))
        cls.keys = {b: su.decode_member_key(su.encode_member_key(scheme.issue(pp, cls.msk, b))) for b in [(0, 0), (0, 1), (1, 0)]}

    def test_no_arbitrator(self) -> None:
        su = self.su
        delivery, key = su.send(self.public, self.keys[(0, 1)], 1)
        self.assertEqual(len(key), 32)
        self.assertEqual(su.receive(self.public, self.keys[(0, 0)], delivery), key)
        self.assertEqual(su.receive_failure(self.public, self.keys[(1, 0)], delivery), "miss")

    def test_through_an_arbitrator(self) -> None:
        su = self.su
        certified = su.accept_certificate(self.apk, self.public, su.encode_certificate(self.sigma))
        broadcast, key = su.send_certified(certified, self.keys[(0, 1)], 2)                    # to 01 alone
        self.assertIsNone(su.arbitrate_failure(self.apk, broadcast))
        delivery = su.strip(broadcast)
        self.assertEqual(su.receive(self.public, self.keys[(0, 1)], delivery), key)
        self.assertEqual(su.receive_failure(self.public, self.keys[(0, 0)], delivery), "miss")

    def test_a_member_accepts_their_key_once(self) -> None:
        su = self.su
        data = su.encode_member_key(self.keys[(0, 0)])
        self.assertEqual(su.accept_member_key(self.public, data, (0, 0)), self.keys[(0, 0)])
        with self.assertRaises(Rejected):
            su.accept_member_key(self.public, data, (0, 1))                 # a good key, for someone else
        other, _ = scheme.issuer_setup(su.pp)
        with self.assertRaises(Rejected):
            su.accept_member_key(other, data, (0, 0))                       # another issuer's
        with self.assertRaises(Malformed):
            su.accept_member_key(self.public, data[:-1], (0, 0))

    def test_a_certificate_is_accepted_before_it_is_sent_under(self) -> None:
        su = self.su
        good = su.encode_certificate(self.sigma)
        self.assertEqual(su.accept_certificate(self.apk, self.public, good).sigma, self.sigma)
        marked = su.encode_certificate(replace(self.sigma, Y2=self.sigma.Y2*5))
        _, other_apk = scheme.arb_setup(su.pp)
        other, _ = scheme.issuer_setup(su.pp)
        for apk, mpk, data in [(self.apk, self.public, marked), (other_apk, self.public, good), (self.apk, other, good)]:
            with self.assertRaises(Rejected):
                su.accept_certificate(apk, mpk, data)

    def test_tampering(self) -> None:
        su = self.su
        delivery, key = su.send(self.public, self.keys[(0, 1)], 1)
        me = self.keys[(0, 0)]
        # the proof's last scalar, changed in its least significant byte so that it stays below q
        flipped_proof = delivery[:-32] + bytes([delivery[-32] ^ 1]) + delivery[-31:]
        self.assertEqual(su.receive_failure(self.public, me, flipped_proof), "V3")
        flipped_A1 = bytes([delivery[0]]) + bytes([delivery[1] ^ 1]) + delivery[2:]
        self.assertEqual(su.receive_failure(self.public, me, flipped_A1), "miss")       # a hit turned into a miss
        self.assertEqual(su.receive_failure(self.public, me, delivery[:-1]), "malformed")
        self.assertEqual(su.arbitrate_failure(self.apk, b"\x00"*su.broadcast_size), "malformed")

    def test_a_miss_reads_only_the_ciphertext(self) -> None:
        # garbage after the ciphertext does not matter to someone the delivery is not for
        su = self.su
        delivery, _ = su.send(self.public, self.keys[(0, 1)], 1)
        cut = 64 + su.ciphertext_size
        garbage = delivery[:cut] + b"\xff"*(len(delivery) - cut)
        self.assertEqual(su.receive_failure(self.public, self.keys[(1, 0)], garbage), "miss")
        self.assertEqual(su.receive_failure(self.public, self.keys[(0, 0)], garbage), "malformed")


class Vectors(unittest.TestCase):
    """The stored sender-to-recipient vectors: what another implementation has to reproduce."""

    def check(self, curve: str) -> None:
        stored = json.loads(make_vectors.path(curve).read_text())
        su = make_vectors.SUITES[curve](make_vectors.L, None)
        self.assertEqual(stored["suite"], su.name)
        h = bytes.fromhex
        mpk = su.decode_public_key(h(stored["issuer_public_key"]))
        recipient = su.accept_member_key(mpk, h(stored["recipient_key"]), (0, 0))
        self.assertEqual(su.curve.encode(su.pp.H), h(stored["commitment_base"]))
        outsider = su.decode_member_key(h(stored["outsider_key"]))
        # the acceptance criterion
        self.assertEqual(su.receive(mpk, recipient, h(stored["delivery"])), h(stored["key"]))
        self.assertEqual(su.receive_failure(mpk, outsider, h(stored["delivery"])), "miss")
        self.assertIsNone(su.arbitrate_failure(su.decode_arbitrator_key(h(stored["arbitrator_key"])), h(stored["broadcast"])))
        self.assertEqual(su.strip(h(stored["broadcast"])), h(stored["delivery"]))
        # and the vector is what the seed gives: nothing about the encodings or the sampling moved
        self.assertEqual(make_vectors.build(curve), stored)

    def check_tier1(self, curve: str) -> None:
        """Tier 1: the blinder is given, so nothing here depends on the encoding of G_T."""
        from coterie.construction.policy import encode
        from coterie.construction.proof import Witness, subtree_relations
        from coterie.hazmat import zipe
        stored = json.loads(make_vectors.path_tier1(curve).read_text())
        su = make_vectors.SUITES[curve](make_vectors.L, None)
        pp, h = su.pp, bytes.fromhex
        size = su.curve.SCALAR_BYTES
        def scalars(name: str) -> list:
            data = h(stored[name])
            return [su.curve.decode_scalar(data[i:i + size]) for i in range(0, len(data), size)]
        self.assertEqual(su.curve.encode(pp.H), h(stored["commitment_base"]))
        mpk = su.decode_public_key(h(stored["issuer_public_key"]))
        apk = su.decode_arbitrator_key(h(stored["arbitrator_key"]))
        sender = su.accept_member_key(mpk, h(stored["sender_key"]), (0, 1))
        su.accept_certificate(apk, mpk, h(stored["certificate"]))
        rho, s = scalars("rho")[0], scalars("witness_s")[0]
        beta = su.decode_broadcast(h(stored["broadcast"]))
        # the blinded key and the ciphertext are determined by rho, the target and s
        self.assertEqual(su.encode_public_key(mpk.scaled(rho)), h(stored["blinded_public_key"]))
        self.assertEqual(beta.mpk, mpk.scaled(rho))
        self.assertEqual(beta.ct, zipe.ciphertext(beta.mpk, encode((0, 1), 1), s))
        # the witness opens every other field: relations (a) to (e) of the statement
        mu, f, g = scalars("witness_mu"), scalars("witness_f"), scalars("witness_g")
        w = Witness(s=s, mu=((mu[0], mu[1]),), b=(0, 1), t=tuple(scalars("witness_t")), f=(f[0], f[1]), g=(g[0], g[1]))
        self.assertTrue(subtree_relations(pp, scheme.statement(beta.mpk, beta), w))
        # both verifiers accept: the arbitrator on the certified form, a member's Check on [rho]mpk
        self.assertIsNone(su.arbitrate_failure(apk, h(stored["broadcast"])))
        self.assertTrue(scheme.check(pp, mpk.scaled(rho), su.decode_delivery(h(stored["delivery"]))))
        self.assertEqual(su.strip(h(stored["broadcast"])), h(stored["delivery"]))
        # but rho was given, not derived, so Receive itself does not accept
        self.assertEqual(su.receive_failure(mpk, sender, h(stored["delivery"])), "miss")
        self.assertEqual(make_vectors.build_tier1(curve), stored)

    def check_gauges(self, curve: str) -> None:
        """The gauge vectors: a tagged broadcast to every depth, the gauges true of it, and
        gauges that must be refused."""
        from coterie.roles import Shown
        stored = json.loads(make_vectors.path_gauges(curve).read_text())
        su = make_vectors.SUITES[curve](make_vectors.GAUGE_L, None)
        pp, h = su.pp, bytes.fromhex
        self.assertEqual(stored["suite"], su.name)
        self.assertEqual(su.curve.encode(pp.H), h(stored["commitment_base"]))
        issuer_key = h(stored["issuer_public_key"])
        members = {leaf: su.accept_membership(issuer_key, h(key), tuple(int(c) for c in leaf))
                   for leaf, key in stored["member_keys"].items()}
        members[stored["sender"]].for_arbitrator(h(stored["arbitrator_key"]), h(stored["certificate"]))
        arbitrator = su.arbitrator_verifier(h(stored["arbitrator_key"]))
        cases = stored["cases"]
        self.assertEqual([case["depth"] for case in cases], list(range(make_vectors.GAUGE_L + 1)))
        for at, case in enumerate(cases):
            tag, delivery, broadcast = h(case["tag"]), h(case["delivery"]), h(case["broadcast"])
            other = cases[(at + 1) % len(cases)]                    # another broadcast by the same sender
            expected = [Shown(g["kind"], g["level"], tuple(int(c) for c in g["bits"]) if "bits" in g else None)
                        for g in case["gauges"]]
            self.assertEqual(tag, b"".join(h(g["record"]) for g in case["gauges"]))
            self.assertEqual(sorted(case["accepted_by"] + case["missed_by"]), sorted(members))
            self.assertEqual(su.strip(broadcast), delivery)         # the relay's slice
            blinded = su.decode_public_key(h(case["blinded_public_key"]))
            self.assertEqual(su.curve.encode(blinded.A[0]), su._open(delivery)[0])  # the A_1' of the delivery
            for leaf in case["missed_by"]:
                self.assertEqual(members[leaf].receive_failure(delivery, tag), "miss")
            # A proof check takes seconds on these backends, so one reader per case opens it: the
            # member furthest from the sender that is still addressed. Over the four depths that
            # is each member once.
            reader = case["accepted_by"][-1]
            with self.subTest(curve=curve, depth=case["depth"], reader=reader):
                opened = members[reader].open(delivery, tag)
                assert opened is not None
                self.assertEqual(opened.key, h(case["key"]))
                self.assertEqual(opened.shown(tag), expected)                       # all of them, in order
                for g, shown in zip(case["gauges"], expected):                      # and each alone
                    self.assertEqual(opened.shown(h(g["record"])), [shown])
                for g in case["refused_gauges"]:
                    self.assertIsNone(opened.shown(h(g["record"])), g)
                for g in other["gauges"]:                                           # true of another broadcast
                    self.assertIsNone(opened.shown(h(g["record"])), g)
        self.assertEqual(sorted(case["accepted_by"][-1] for case in cases), sorted(members))
        # once, on the first case: the arbitrator accepts with the tag, a member refuses without
        # it, and with the blinded key given Check needs no encoding of G_T
        case = cases[0]
        tag, delivery, broadcast = h(case["tag"]), h(case["delivery"]), h(case["broadcast"])
        self.assertTrue(arbitrator.check(broadcast, tag))
        self.assertEqual(members[stored["sender"]].receive_failure(delivery), "V3")
        blinded = su.decode_public_key(h(case["blinded_public_key"]))
        self.assertTrue(scheme.check(pp, blinded, su.decode_delivery(delivery), tag=tag))
        # the reach gauges that are true are exactly those the depth allows, and every origin level
        for case in cases:
            j, l = case["depth"], make_vectors.GAUGE_L
            kinds = [(g["kind"], g["level"]) for g in case["gauges"]]
            self.assertEqual(kinds, [("no wider than", k) for k in range(1, j + 1)]
                                    + [("at least as wide as", k) for k in range(j, l)]
                                    + [("origin", k) for k in range(1, l + 1)])
            self.assertEqual(len(case["gauges"]) + len(case["refused_gauges"]), 4*l)
        self.assertEqual(make_vectors.build_gauges(curve), stored)

    def test_bn254_gauges(self) -> None:
        self.check_gauges("bn254")

    def test_bls12_381_gauges(self) -> None:
        self.check_gauges("bls12-381")

    def test_bn254(self) -> None:
        self.check("bn254")

    def test_bn254_tier1(self) -> None:
        self.check_tier1("bn254")

    def test_bls12_381_tier1(self) -> None:
        self.check_tier1("bls12-381")

    def test_bls12_381(self) -> None:
        self.check("bls12-381")


if __name__ == "__main__":
    unittest.main()
