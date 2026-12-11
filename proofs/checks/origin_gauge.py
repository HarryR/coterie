# The single-scalar origin gauge (paper/README.md#gauges, proved in #gauge-security), checked
# exactly in small fields.
# Run from the repository root:  make checks
#
# The gauge to level k is the prefix p_1..p_k and T = sum_i 2^(k-i) t_i. The verifier checks
#   sum_i [2^(k-i)] Q_i = [val(p)] G_1 + [T] H,     val(p) = sum_i 2^(k-i) p_i
# Everything here is in exponents modulo a small prime q. A point of G_1 is a PAIR (g, h) of
# coefficients on G_1 and H: comparing pairs is what a prover who knows no relation between
# G_1 and H is held to (commitment binding), so a commitment is the pair (b_i, t_i).
#   1  For committed BITS and 2^k <= q: exactly one (prefix, T) verifies, the true prefix with
#      the weighted sum of the openings. Every commitment vector, every claim, every T. Levels
#      up to 3 (level 4 at q = 17 is left out for time).
#   2  The guard is needed: when 2^k > q there are commitment vectors for which a FALSE prefix
#      verifies, with the same T (two prefixes that are the same number modulo q).
#   3  Committed values that are not bits can verify for a bit prefix they are not. The paper's
#      proof therefore needs the extracted vector to be an issued credential (bits), which is
#      the membership conclusion of restriction soundness: this prints an example.
#   4  The weight vectors of different levels are linearly independent, so the scalars of other
#      levels do not determine the scalar of a level that was not opened (the rank is the
#      number of levels, for every subset of levels).
#   5  The replay step's vector is explicit: u = e_k - 2 e_(k+1) (e_l at the last level) has
#      <v_k, u> = 1 and <v_j, u> = 0 for every other level j, in every field tried.
# proofs/Origin.ec proves the binding step and the uniqueness of a prefix below q in EasyCrypt.
# Items 2 and 3 are counterexamples: they show the guard and the bit condition are needed.
# What is NOT computed: extraction from the sender's proof, the membership conclusion, the
# discrete-log reductions, and the privacy hybrids.
import itertools


def weights(k):
    return [2**(k - 1 - i) for i in range(k)]


def verifies(q, commitments, prefix, T):
    """commitments: [(b_i, t_i)] for the first k positions, as coefficient pairs on (G_1, H)."""
    k = len(prefix)
    w = weights(k)
    g = sum(w_i*b for w_i, (b, _) in zip(w, commitments)) % q
    h = sum(w_i*t for w_i, (_, t) in zip(w, commitments)) % q
    return g == sum(w_i*p for w_i, p in zip(w, prefix)) % q and h == T % q


def accepted(q, commitments):
    k = len(commitments)
    return {(p, T) for p in itertools.product((0, 1), repeat=k) for T in range(q) if verifies(q, commitments, p, T)}


def check_bits(q, max_level):
    """Every commitment vector, claim and T, for the levels up to `max_level` that pass the guard."""
    cases = 0
    k = 1
    while 2**k <= q and k <= max_level:
        for b in itertools.product((0, 1), repeat=k):
            for t in itertools.product(range(q), repeat=k):
                truth = (b, sum(w_i*t_i for w_i, t_i in zip(weights(k), t)) % q)
                assert accepted(q, list(zip(b, t))) == {truth}, (q, k, b, t)
                cases += 1
        k += 1
    return k - 1, cases


def guard_counterexample(q):
    k = 1
    while 2**k <= q:
        k += 1                                              # the first level with 2^k > q
    for b in itertools.product((0, 1), repeat=k):
        got = accepted(q, [(b_i, 0) for b_i in b])
        if len(got) > 1:
            return k, b, sorted(got)
    raise AssertionError("no collision found past the guard")


def non_bit_example(q):
    for b in itertools.product(range(q), repeat=2):
        if all(b_i in (0, 1) for b_i in b):
            continue
        got = accepted(q, [(b_i, 0) for b_i in b])
        if got:
            return b, sorted(got)
    raise AssertionError("no example")


def rank(rows, q):
    rows, r = [list(row) for row in rows], 0
    for col in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] % q), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = pow(rows[r][col], -1, q)
        rows[r] = [x*inv % q for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] % q:
                f = rows[i][col]
                rows[i] = [(x - f*y) % q for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def check_levels(q, l):
    """Every subset of levels 1..l: its weight vectors (padded with zeros to length l) have
    full rank, so no level's vector is a combination of the others'."""
    subsets = 0
    for size in range(1, l + 1):
        for levels in itertools.combinations(range(1, l + 1), size):
            rows = [weights(k) + [0]*(l - k) for k in levels]
            assert rank(rows, q) == len(levels), (q, levels)
            subsets += 1
    return subsets


def check_dual(q, l):
    """u = e_k - 2 e_(k+1) picks out level k among the level weight vectors."""
    for k in range(1, l + 1):
        u = [0]*l
        u[k - 1] = 1
        if k < l:
            u[k] = -2
        for j in range(1, l + 1):
            v = weights(j) + [0]*(l - j)
            assert sum(a*b for a, b in zip(v, u)) % q == (1 if j == k else 0), (q, l, k, j)
    return l


if __name__ == "__main__":
    for q, max_level in ((5, 2), (7, 2), (11, 3), (13, 3), (17, 3)):
        k, cases = check_bits(q, max_level)
        print(f"q={q:2d}: levels 1..{k}, {cases} commitment vectors, exactly the true (prefix, T) verifies in each")
    for q in (5, 7, 11):
        k, b, got = guard_counterexample(q)
        print(f"q={q:2d}: past the guard at level {k}, committed {b} verifies as {[p for p, _ in got]}")
    b, got = non_bit_example(7)
    print(f"q= 7: committed non-bits {b} verify as the bit prefix {got[0][0]}")
    for q, l in ((7, 6), (11, 6), (13, 7), (251, 7)):
        print(f"q={q:3d}: {check_levels(q, l)} subsets of levels 1..{l}, weight vectors independent in each")
    for q, l in ((5, 6), (7, 8), (251, 12)):
        print(f"q={q:3d}: the explicit vector e_k - 2 e_(k+1) is dual to level k, for every k of {check_dual(q, l)}")
    print("ok")
