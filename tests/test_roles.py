# The application layer (coterie/roles.py): the five scenarios of the developer-experience
# handover, on BN254 with two id bits. Everything between parties is bytes.
# Run from sketch/:  make test
import importlib.util
import unittest

if importlib.util.find_spec("py_ecc") is None:          # the real curves are an optional dependency
    raise unittest.SkipTest("py_ecc is not installed")

import coterie
from coterie import Malformed, Rejected


class Roles(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.suite = suite = coterie.bn254(l=2)
        cls.issuer = issuer = suite.create_issuer()
        cls.credentials = {leaf: issuer.issue(leaf) for leaf in [(0, 0), (0, 1), (1, 0)]}
        cls.members = {leaf: suite.accept_membership(issuer.public_key, cred, leaf) for leaf, cred in cls.credentials.items()}
        cls.arbitrator = suite.create_arbitrator()
        cls.certificate = cls.arbitrator.certify(issuer.public_key)

    # 1. Issue and accept a credential
    def test_accepting_a_credential(self) -> None:
        suite, issuer = self.suite, self.issuer
        me = self.members[(0, 1)]
        self.assertEqual((me.leaf, me.issuer_public_key, me.credential), ((0, 1), issuer.public_key, self.credentials[(0, 1)]))
        with self.assertRaises(Rejected):                           # a good credential, for another leaf
            suite.accept_membership(issuer.public_key, self.credentials[(0, 0)], (0, 1))
        other = suite.create_issuer()
        with self.assertRaises(Rejected):                           # from a different issuer
            suite.accept_membership(other.public_key, self.credentials[(0, 1)], (0, 1))
        with self.assertRaises(Malformed):
            suite.accept_membership(issuer.public_key, self.credentials[(0, 1)][:-1], (0, 1))
        with self.assertRaises(Malformed):
            suite.accept_membership(issuer.public_key[:-1], self.credentials[(0, 1)], (0, 1))
        for bad in [(0, 1, 1), (0, 2), (0,)]:
            with self.assertRaises(ValueError):
                issuer.issue(bad)
        # what was stored restores the membership
        self.assertEqual(suite.accept_membership(me.issuer_public_key, me.credential, me.leaf), me)

    # 2. Send directly and receive
    def test_direct_send_and_receive(self) -> None:
        sender, inside, outside = self.members[(0, 1)], self.members[(0, 0)], self.members[(1, 0)]
        delivery, key = sender.send(depth=1)                        # 01 at depth 1 addresses prefix 0
        self.assertEqual(len(key), 32)
        self.assertEqual(inside.receive(delivery), key)
        self.assertIsNone(outside.receive(delivery))                # a miss is a routine None
        self.assertEqual(outside.receive_failure(delivery), "miss")
        narrower, narrower_key = sender.send(depth=2)               # 01 alone
        self.assertIsNone(inside.receive(narrower))
        self.assertEqual(sender.receive(narrower), narrower_key)
        self.assertIsNone(inside.receive(delivery[:-1]))            # damaged: also None, no exception
        with self.assertRaises(ValueError):
            sender.send(depth=3)

    # 3 and 4. A checking arbitrator: accept the certificate once, check with the public key only
    def test_through_a_checking_arbitrator(self) -> None:
        suite, arbitrator = self.suite, self.arbitrator
        sender, inside = self.members[(0, 1)], self.members[(0, 0)]
        certified = sender.for_arbitrator(arbitrator.public_key, self.certificate)
        inside.for_arbitrator(arbitrator.public_key, self.certificate)     # the same public certificate serves another member
        b1, k1 = certified.send(depth=1)
        b2, k2 = certified.send(depth=1)
        self.assertNotEqual((b1, k1), (b2, k2))                     # fresh randomness, no acceptance repeated
        self.assertEqual(len(b1), suite.broadcast_size)

        verifier = suite.arbitrator_verifier(arbitrator.public_key)   # the public key is enough to check
        delivery = verifier.check_and_strip(b1)
        assert delivery is not None
        self.assertEqual(delivery, suite.strip(b1))
        self.assertEqual(inside.receive(delivery), k1)              # the ordinary receive call
        tampered = b1[:-32] + bytes([b1[-32] ^ 1]) + b1[-31:]      # the last scalar's least significant byte
        self.assertIsNone(verifier.check_and_strip(tampered))       # a failed check yields no delivery
        self.assertEqual(verifier.failure(tampered), "V3")
        self.assertEqual(len(suite.strip(tampered)), suite.delivery_size)   # the bare projection is still available
        self.assertIsNone(suite.create_arbitrator().verifier().check_and_strip(b1))   # another arbitrator's key

        direct, key = sender.send(depth=1)                          # the original membership still sends directly
        self.assertEqual(inside.receive(direct), key)

    def test_a_certificate_is_rejected_before_use(self) -> None:
        sender = self.members[(0, 1)]
        other_arbitrator = self.suite.create_arbitrator()
        other_issuer = self.suite.create_issuer()
        with self.assertRaises(Rejected):                           # checked against the wrong arbitrator key
            sender.for_arbitrator(other_arbitrator.public_key, self.certificate)
        with self.assertRaises(Rejected):                           # a certificate on some other issuer's key
            sender.for_arbitrator(self.arbitrator.public_key, self.arbitrator.certify(other_issuer.public_key))
        with self.assertRaises(Malformed):
            sender.for_arbitrator(self.arbitrator.public_key, self.certificate[:-1])

    # 5. Receive with many memberships
    def test_keyring(self) -> None:
        suite = self.suite
        elsewhere = suite.create_issuer()
        keyring = suite.keyring()
        keyring.add("research", self.members[(0, 0)])
        keyring.add("engineering", suite.accept_membership(elsewhere.public_key, elsewhere.issue((0, 0)), (0, 0)))
        keyring.add("research, again", self.members[(0, 0)])        # a second label for one credential
        keyring.add("desk", self.members[(0, 1)])
        self.assertEqual(len(keyring), 4)

        miss, _ = self.members[(1, 0)].send(depth=2)                # for 10 alone
        self.assertIsNone(keyring.receive_first(miss))
        self.assertEqual(keyring.trials, 3)                         # one trial per distinct credential, not per label
        self.assertEqual(keyring.receive_matches(miss), [])

        delivery, key = self.members[(0, 1)].send(depth=1)          # prefix 0: two local leaves accept
        first = keyring.receive_first(delivery)
        assert first is not None
        self.assertEqual((first.label, first.key, first.membership), ("research", key, self.members[(0, 0)]))
        self.assertEqual(keyring.trials, 1)                         # stopped at the first match
        self.assertEqual([(m.label, m.key) for m in keyring.receive_matches(delivery)],
                         [("research", key), ("research, again", key), ("desk", key)])
        self.assertEqual(keyring.trials, 3)

        self.assertIsNone(keyring.receive_first(delivery[:-1]))     # damaged
        self.assertEqual(keyring.trials, 0)
        with self.assertRaises(ValueError):
            keyring.add("desk", self.members[(1, 0)])               # label in use
        with self.assertRaises(ValueError):
            longer = coterie.bn254(l=3)
            issuer3 = longer.create_issuer()
            keyring.add("other suite", longer.accept_membership(issuer3.public_key, issuer3.issue((0, 0, 0)), (0, 0, 0)))


if __name__ == "__main__":
    unittest.main()
