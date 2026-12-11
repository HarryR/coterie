# The statistical claims of "What a gauge proves and what it reveals"
# (paper/README.md#gauge-security), checked exactly in small fields.
# Run from the repository root:  make checks
#
# Everything is in exponents modulo a small prime q; a point is its discrete log.
#   shape  One id position of the sender proof, a three-way OR whose branches share the anchor
#        [s_i]A_1' = C_{0,1}. If the ciphertext has NONE of the three shapes for the s fixed by
#        C_0, then for any first messages at most one ROOT challenge has an accepting answer.
#        If it has a shape, the true branch answers every local challenge for honest first messages.
#   reach  The equal-exponent proof of a reach statement: for a false statement and any first
#        messages, at most one challenge has an accepting answer.
#   law    A reach proof simulated by choosing (c, z) first has the honest law.
# What is NOT computed: the union over hash queries, the Q parts of the pinned branches (always
# soluble, so they do not constrain), and anything about extraction or privacy hybrids.
# proofs/LinearSigma.ec and proofs/GaugeBound.ec prove the one-challenge facts for any linear map
# and any q. This script checks the paper's CONCRETE branch maps, with their shared anchor.
import itertools
import random
from collections import Counter


def admissible(q, F, Y, R):
    """The challenges d for which some response z has F(z) = R + d*Y. F is a list of
    coefficients (one witness scalar s_i): F(z) = (z*f for f in F)."""
    return {d for d in range(q) if any(all((z*f - r - d*y) % q == 0 for f, y, r in zip(F, Y, R)) for z in range(q))}


def check_or(q, sample=None):
    """Every first message when `sample` is None (q = 3); otherwise that many random ones per
    false statement, over three choices of the bases, with a fixed seed."""
    rng = random.Random(1)
    cases = false_cases = 0
    a, u = 1, 1                                     # A_1' and U' as exponents, both nonzero
    bases = itertools.product(range(q), range(q)) if sample is None else [(0, 0), (1, 2), (3, 4)]
    for (w, w_next), s in itertools.product(bases, range(1, q)):
        C0 = (s*a) % q
        shapes = {(s*(w + u)) % q: "pinned 0", (s*(w - u)) % q: "pinned 1"}
        for C, Cn in itertools.product(range(q), repeat=2):
            true_shape = C in shapes or (C == (s*w) % q and Cn == (s*w_next) % q)
            maps = [([a, w + u], [C0, C]), ([a, w - u], [C0, C]), ([a, w, w_next], [C0, C, Cn])]
            # a sample of first messages is enough for the true case; the false case takes all
            if sample is None:
                firsts = itertools.product(itertools.product(range(q), repeat=2), itertools.product(range(q), repeat=2),
                                           itertools.product(range(q), repeat=3))
            else:
                firsts = (tuple(tuple(rng.randrange(q) for _ in range(n)) for n in (2, 2, 3)) for _ in range(sample))
            for n, (R1, R2, R3) in enumerate(firsts):
                if true_shape and n >= 20:
                    break
                d = [admissible(q, F, Y, R) for (F, Y), R in zip(maps, (R1, R2, R3))]
                roots = {(d1 + d2 + d3) % q for d1 in d[0] for d2 in d[1] for d3 in d[2]}
                if true_shape:
                    # with first messages in the image of its map, a true branch answers every local challenge
                    honest = [tuple((3*f) % q for f in F) for F, _ in maps]
                    assert any(len(admissible(q, F, Y, R)) == q for (F, Y), R in zip(maps, honest))
                else:
                    assert len(roots) <= 1, (q, w, w_next, s, C, Cn, R1, R2, R3, roots)
                    false_cases += 1
                cases += 1
    return cases, false_cases


def check_equal_exponent(q):
    cases = 0
    for a, b, s, s2 in itertools.product(range(1, q), range(1, q), range(q), range(q)):
        if s == s2:
            continue                                # the false statement: C_0 = s*A', C_i = s2*B, s != s2
        for R in itertools.product(range(q), repeat=2):
            assert len(admissible(q, [a, b], [(s*a) % q, (s2*b) % q], R)) <= 1
            cases += 1
    return cases


def check_simulation(q):
    for s in range(q):
        honest = Counter((c, (r + c*s) % q) for r in range(q) for c in range(q))      # c is the oracle's value
        simulated = Counter((c, z) for c in range(q) for z in range(q))
        assert honest == simulated
    return q


if __name__ == "__main__":
    for q, sample in ((3, None), (5, 300), (7, 100)):
        cases, false_cases = check_or(q, sample)
        how = "every first message" if sample is None else f"{sample} random first messages per statement"
        print(f"q={q}: one id position, {how}: {false_cases} false cases, at most one root challenge each")
    for q in (3, 5, 7):
        print(f"q={q}: equal-exponent proof, {check_equal_exponent(q)} false statements with first messages: at most one challenge each")
    print("simulated reach proofs have the honest law at q =", [check_simulation(q) for q in (3, 5, 7, 11)])
    print("ok")
