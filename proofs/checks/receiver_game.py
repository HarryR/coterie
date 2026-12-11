# The receiver game, "Acceptance outside the encoded target" (paper/README.md#receiver-game).
# Run from the repository root:  make checks
#
# The proof uses three facts. Each is computed here; the deferred sampling of r is argued in
# the paper, not computed.
#   1. For a leaf outside the encoded subtree, <x, y> is the number of pinned bits that differ,
#      so it lies in 1..l.
#   2. As r runs over the nonzero scalars, K^ = K * g^(-z r c t) runs over every point other
#      than K exactly once (z, c, t nonzero).
#   3. Against a random oracle into the nonzero scalars, the best choice of filter point wins
#      with probability at most (N + 1)/(q - 1), N the number of earlier oracle inputs.
import itertools
from fractions import Fraction
from coterie.construction.policy import encode, key_vector


def inner(x, y):
    return sum(x_i*y_i for x_i, y_i in zip(x, y))


def check_mismatch_count():
    cases = 0
    for l in range(1, 6):
        ids = list(itertools.product([0, 1], repeat=l))
        for b in ids:
            for j in range(l + 1):
                x = encode(b, j)
                for other in ids:
                    differ = sum(1 for i in range(j) if b[i] != other[i])
                    assert inner(x, key_vector(other)) == differ, (b, j, other)
                    cases += 1
    return cases


def check_covering():
    cases = 0
    for q in (3, 5, 7, 11):
        nonzero = range(1, q)
        for z, c in itertools.product(nonzero, repeat=2):
            for t in range(1, q):                   # t <= l < q
                hit = sorted((-z*r*c*t) % q for r in nonzero)
                assert hit == list(nonzero), (q, z, c, t)
                cases += 1
    return cases


def best_win_probability(q: int, N: int) -> Fraction:
    """Points are exponents mod q, K is 0, K^ is uniform on 1..q-1. The adversary has seen the
    oracle at N inputs of its choice and then fixes the value rho' that the filter needs.
    Exact maximum over the adversary's choices, averaged over the oracle."""
    others = list(range(1, q))
    worst = Fraction(0)
    for old in itertools.combinations(range(q), N):         # K itself may be an old input
        total = Fraction(0)
        tables = list(itertools.product(others, repeat=N))
        for table in tables:
            seen = dict(zip(old, table))
            best = Fraction(0)
            for rho in others:                              # the adversary's choice
                p = Fraction(0)
                for K_hat in others:                        # uniform over q - 1 points
                    if K_hat in seen:
                        p += Fraction(1, q - 1) if seen[K_hat] == rho else 0
                    else:
                        p += Fraction(1, q - 1) * Fraction(1, q - 1)
                best = max(best, p)
            total += best
        worst = max(worst, total / len(tables))
    return worst


if __name__ == "__main__":
    print("mismatch count equals <x, y>:", check_mismatch_count(), "cases")
    print("r covers the other points exactly once:", check_covering(), "cases")
    for q, N in [(5, 0), (5, 1), (5, 2), (7, 0), (7, 1), (7, 2), (7, 3)]:
        exact = best_win_probability(q, N)
        bound = min(Fraction(1), Fraction(N + 1, q - 1))
        assert exact <= bound, (q, N, exact, bound)
        print(f"q={q} N={N}: best filter wins with {exact} (bound {bound})")
    print("ok")
