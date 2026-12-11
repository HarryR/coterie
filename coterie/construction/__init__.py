"""The construction: the scheme of section 3 of paper/README.md, built from coterie.hazmat.

    policy      encoding a subtree, and the counting table (3.2, 4.1)
    proof       the statement, the witness and the relations (a)-(e); the sender's proof,
                a Fiat-Shamir transcript of 9l + 8 field elements (2.6, 3.4, appendix)
    scheme      setup, issuance, Broadcast, Check, ArbCheck, Receive (3.1, 3.3-3.5)

Each function mirrors an algorithm of the draft, with its step numbers, and takes the public
parameters pp first.

This is the scheme, but it is not yet the layer to build on:
  - It works on objects, never bytes. Nothing that arrives from elsewhere is checked to be on
    the curve or in the group.
  - pp is whatever the caller passes: nothing binds a curve, an id length and the hashes
    together under one name.
  - `scheme.check` takes any public key and `scheme.broadcast_vector` any vector. They exist
    for the arbitrator, for tests and for other policies. A member uses `receive`, which runs
    the check against their own issuer's key; a sender uses `broadcast`.
  - `scheme.prepare` returns a `Draft`, which holds the witness and the derived point K.
  - Only the subtree policy has a proof. `proof.opened` is a stand-in for other policies that
    puts the witness in the clear; anything built with it hides nothing.
"""
