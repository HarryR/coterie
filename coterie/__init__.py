"""Coterie: hidden-target broadcast with restricted senders and an issuer-blind arbitrator.

A model of the construction in paper/DRAFTv2.md, written to match it function by function.
The scheme is a key encapsulation: a broadcast carries no payload, and what the addressed
members get is a key.
NOT A SECURE IMPLEMENTATION: the sender's proof is a stand-in that carries the witness in the
clear (proof.py), whichever curve it runs on.

    params      pp, the public parameters every algorithm takes first
    curve/      the pairing group: base.py is the interface, symbolic.py the symbolic model
                (discrete logs as sympy expressions), bn254.py a real curve
    zipe        base layer: zero-inner-product predicate encryption (draft 2.1, 2.2)
    sig         the arbitrator's certificate: signatures on equivalence classes (2.3)
    hashes      H_rho and KDF (2.5)
    proof       the statement, the witness and the relations (a)-(e) (2.6, 3.4)
    policy      encoding a subtree, and the counting table (3.2, 4.1)
    scheme      setup, issuance, Broadcast, Check, ArbCheck, Receive (3.1, 3.3-3.5)
"""

__version__ = "0.2.0"
