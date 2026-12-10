"""Coterie: hidden-target broadcast with restricted senders and an issuer-blind arbitrator.

A SYMBOLIC MODEL of the construction in paper/DRAFTv2.md, not an implementation. Group elements
carry their discrete logs as sympy expressions, so every "secret" is visible and nothing here
is secure. It exists to check that the relations of the write-up hold.

    type3       symbolic Type-3 pairing groups
    common      scalar aliases and fresh symbols
    zipe        base layer: zero-inner-product predicate encryption (draft 2.1, 2.2)
    spseq       the arbitrator's certificate: signatures on equivalence classes (draft 2.3)
    flow_zipe   setup, broadcast, the arbitrator's check and a member's own check (draft 3)
"""

__version__ = "0.1.0"
