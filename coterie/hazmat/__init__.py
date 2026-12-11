"""The building blocks, section 2 of paper/README.md, exactly as written. HAZARDOUS: these
are primitives, and nothing here stops you misusing them.

    params      pp, the public parameters every algorithm takes first
    curve/      the pairing group: base.py is the interface; symbolic.py (discrete logs as
                sympy expressions), bn254.py and bls12_381.py implement it
    zipe        zero-inner-product predicate encryption (2.1, 2.2)
    sig         signatures on equivalence classes, the arbitrator's certificate (2.3)
    hashes      H_rho and KDF (2.5)
    sigma       the algebra of a proof of knowledge of a preimage under a linear map (2.6)

What makes them hazardous:
  - Raw group elements and scalars, with no validation: a point that arrived from somewhere
    else is trusted to be on the curve and in the group.
  - `zipe` makes a key for any vector and a ciphertext for any vector. Which vectors are safe
    to issue and to send is the construction's business (the counting lemma, 4.1).
  - `zipe.dec` always returns a point, right or wrong, and that point K must never be used as
    a key: a candidate for it can be checked against a broadcast (5.8).
  - `sig` signatures are meant to be malleable. On their own they authenticate a class of
    public keys to the arbitrator and nothing to a member (5.7).
  - The scheme is not here. It is coterie.construction, which is built from these.
"""
