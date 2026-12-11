# "Adversarial certification" (paper/README.md#chosen-arbitrator).
# Run from the repository root:  make checks
#
# Everything is in exponents modulo a small prime q. A verification key is any alpha in Z_q^h,
# zeros included, since the observer chooses it. Computed here:
#   1. Sig.Verify, with its check that Y_1 is not the identity, accepts exactly the triples
#      (phi * <alpha, m>, 1/phi, 1/phi), phi nonzero. No other certificate verifies.
#   2. Without that check other certificates verify, and the adapted certificate then tells two
#      issuers apart. So the proof's step depends on step 1 of Sig.Verify.
#   3. In the auxiliary experiment (the two enrolled vectors in one class), for every accepted
#      enrollment the pair (blinded vector, adapted certificate) has the same law for either
#      issuer.
# The DDH hop to the auxiliary experiment is argued, not computed.
import itertools
from collections import Counter


def inv(a: int, q: int) -> int:
    return pow(a, q - 2, q)


def verifies(q, alpha, m, cert, *, check_identity=True) -> bool:
    Z, y1, y2 = cert
    if any(m_i == 0 for m_i in m):
        return False
    if check_identity and y1 == 0:
        return False
    if sum(a*m_i for a, m_i in zip(alpha, m)) % q != (y1*Z) % q:
        return False
    return y1 == y2


def adapted(q, m, cert, rho):
    """The law of Sig.Adapt(m, cert, rho), as a multiset over psi."""
    Z, y1, y2 = cert
    out = Counter()
    for psi in range(1, q):
        out[(tuple((rho*m_i) % q for m_i in m),
             ((psi*rho*Z) % q, (inv(psi, q)*y1) % q, (inv(psi, q)*y2) % q))] += 1
    return out


def view(q, m, cert):
    """Blinded vector and adapted certificate, over the blinder and the adaptation coins."""
    out = Counter()
    for rho in range(1, q):
        out.update(adapted(q, m, cert, rho))
    return out


def run(q: int, h: int) -> tuple[int, int, int]:
    forms = views = counter_examples = 0
    triples = list(itertools.product(range(q), repeat=3))
    messages = list(itertools.product(range(1, q), repeat=h))
    for alpha in itertools.product(range(q), repeat=h):
        for m in messages:
            w = sum(a*m_i for a, m_i in zip(alpha, m)) % q
            valid = [c for c in triples if verifies(q, alpha, m, c)]
            expected = sorted(((phi*w) % q, inv(phi, q), inv(phi, q)) for phi in range(1, q))
            assert sorted(valid) == expected, (alpha, m)
            forms += 1
            loose = [c for c in triples if verifies(q, alpha, m, c, check_identity=False)]
            if len(loose) > len(valid):
                # with Y_1 = 0 allowed, Z is free whenever <alpha, m> = 0
                assert w == 0
                a, b = (0, 0, 0), (1, 0, 0)
                assert a in loose and b in loose and view(q, m, a) != view(q, m, b)
                counter_examples += 1
            # the other issuer's vector is in the same class: m1 = d * m
            for d in range(1, q):
                m1 = tuple((d*m_i) % q for m_i in m)
                valid1 = [c for c in triples if verifies(q, alpha, m1, c)]
                reference = view(q, m, valid[0])
                for c in valid:
                    assert view(q, m, c) == reference
                for c in valid1:
                    assert view(q, m1, c) == reference
                    views += 1
    return forms, views, counter_examples


if __name__ == "__main__":
    for q, h in [(3, 2), (5, 2), (3, 3)]:
        forms, views, counter_examples = run(q, h)
        print(f"q={q} h={h}: {forms} key and message pairs have exactly the stated certificates; "
              f"{views} enrolled pairs give equal views; "
              f"{counter_examples} pairs break without the identity check")
    print("ok")
