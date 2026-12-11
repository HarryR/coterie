"""Coterie: hidden-target broadcast with restricted senders.

A broadcast key encapsulation: a member addresses a subtree containing its own leaf, and the
members of that subtree, and nobody else, derive the same key.

    import coterie
    suite = coterie.bls12_381(l=4)
    issuer = suite.create_issuer()
    alice = suite.accept_membership(issuer.public_key, issuer.issue((0, 1, 0, 1)), (0, 1, 0, 1))
    delivery, key = alice.send(depth=2)

NOT A SECURE IMPLEMENTATION. It is a model of the paper: nothing is constant-time, the
pairing backends are a symbolic model and a pure-Python library, and neither the code nor the
proofs behind it have had outside review. Only `coterie.suite` validates what it reads;
`coterie.construction` and `coterie.hazmat` work on objects that they trust.

    coterie.roles           what an application holds: Issuer, Arbitrator, Membership, Keyring.
                            Each exists only after the check it depends on has passed
    coterie.suite           a named instantiation (curve, id length, hashes) working on bytes,
                            which validates everything it reads
    coterie.construction    the scheme of section 3 of paper/README.md: the subtree policy,
                            the sender's proof, Broadcast, Check and Receive
    coterie.hazmat          the building blocks of section 2: the pairing group, the base
                            encryption scheme, the certificate, the hashes

hazmat and construction follow the paper function by function, on objects that they trust.
"""
from .roles import (Arbitrator, ArbitratorVerifier, CertifiedMembership, Issuer, Keyring, Malformed, Match,
                    Membership, Opened, Rejected, Sending, Shown)
from .suite import Suite, bls12_381, bn254

__all__ = ["bn254", "bls12_381", "Suite", "Issuer", "Arbitrator", "ArbitratorVerifier", "Membership",
           "CertifiedMembership", "Keyring", "Match", "Sending", "Opened", "Shown", "Malformed", "Rejected"]

__version__ = "0.4.0"
