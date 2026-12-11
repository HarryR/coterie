#!/usr/bin/python3
# An independent check of the paper's appendix (paper/README.md#cgw-transfer), "The modified CGW base
# scheme" (weak attribute hiding with the groups exchanged and T public in G2).
#
# The appendix has four kinds of claim. This script checks the ones that can be computed:
#   [1] the probabilities delta, eta, p_*           exhaustively, in small fields
#   [2] the matrix translation of the middle step   symbolically, for general n
#   [3] that the middle step is an exact equality   exhaustively, q = 3, n = 2; and with the key
#       issued before an adaptively chosen challenge, q = 3, n = 1
#   [4] that the final experiment hides (x, M)       exhaustively, q = 3, n = 1
# The two DDH embeddings are argued in the appendix, not computed; [5] checks the algebra they
# rely on (which elements the simulator can form from what it is given).
# Run from the repository root:  make checks
import itertools
from collections import Counter
from fractions import Fraction
from sympy import Matrix, expand, symbols

def J(h): return (h[1], -h[0])
def dot(a, b, q): return (a[0]*b[0] + a[1]*b[1]) % q
def mv(m, v, q): return ((m[0]*v[0] + m[1]*v[1]) % q, (m[2]*v[0] + m[3]*v[1]) % q)        # m v, m row-major
def mtv(m, v, q): return ((m[0]*v[0] + m[2]*v[1]) % q, (m[1]*v[0] + m[3]*v[1]) % q)       # m^T v

# ---- [1] probabilities ----
def probabilities() -> None:
    for q in (3, 5, 7):
        Z = range(q)
        # eta: a, v with all four coordinates non-zero and a.v != 0
        good = sum(1 for a in itertools.product(Z, repeat=2) for v in itertools.product(Z, repeat=2)
                   if all(a) and all(v) and dot(a, v, q))
        assert 1 - Fraction(good, q**4) == 1 - Fraction(q - 1, q)**4*(1 - Fraction(1, q - 1)), q
        # p_*: for each non-zero f, the d that pass (d != 0 and d f + 1 != 0); and symmetrically
        for f in range(1, q):
            assert Fraction(sum(1 for d in Z if d and (d*f + 1) % q), q) == 1 - Fraction(2, q)
        # conditional on a pass, (d, f) is uniform on the pairs D allows
        pairs = Counter((d, f) for f in range(1, q) for d in Z if d and (d*f + 1) % q)
        assert set(pairs.values()) == {1} and len(pairs) == (q - 1)*(q - 2)
    # delta: Setup succeeds on one draw with probability (1 - 1/q)^(2n + 6). q = 3, n = 1.
    q, n = 3, 1
    ok = total = 0
    for a in itertools.product(range(q), repeat=2):
        for v in itertools.product(range(q), repeat=2):
            for k in itertools.product(range(q), repeat=2):
                for u in itertools.product(range(q), repeat=4):
                    ua = mtv(u, a, q)
                    step3 = dot(ua, v, q) != 0                      # a^T u v != 0
                    head = all(a) and all(ua) and dot(k, a, q) != 0
                    for w in itertools.product(range(q), repeat=4):
                        total += 1
                        ok += step3 and head and all(mtv(w, a, q))
    assert Fraction(ok, total) == Fraction(q - 1, q)**(2*n + 6)
    print("[1] eta, p_* and the law of the directions given a pass: exact for q = 3, 5, 7;")
    print("    Setup succeeds with probability (1 - 1/q)^(2n+6): exact for q = 3, n = 1")

# ---- [2] the translation, symbolically ----
def translation(n: int = 3) -> None:
    a = Matrix(symbols('a1 a2')); v = Matrix(symbols('v1 v2')); k = Matrix(symbols('k1 k2'))
    c = Matrix(symbols('c1 c2')); h = Matrix(symbols('h1 h2')); tau, r2, theta2 = symbols('tau r2 theta2')
    u = Matrix(2, 2, symbols('u1:5')); om = [Matrix(2, 2, symbols(f'w{i}_1:5')) for i in range(n)]
    x = symbols(f'x1:{n + 1}'); y = symbols(f'y1:{n + 1}'); y2 = symbols(f'yy1:{n + 1}')
    a_perp = Matrix([a[1], -a[0]]); v_perp = Matrix([v[1], -v[0]])
    L = a_perp * v_perp.T
    u_ = u + tau*L
    om_ = [om[i] - x[i]*tau*L for i in range(n)]
    zero = lambda m: all(expand(e) == 0 for e in m)
    # the public images, and T, do not move
    assert zero(u_.T*a - u.T*a) and all(zero(om_[i].T*a - om[i].T*a) for i in range(n))
    # the challenge does not move, for ANY c (normal or semi-functional)
    assert all(zero((x[i]*u_ + om_[i]).T*c - (x[i]*u + om[i]).T*c) for i in range(n))
    # any other key, ordinary or semi-functional (its h is on the line of v), does not move
    Wy2 = sum((y2[i]*om[i] for i in range(n)), Matrix.zeros(2, 2)); Wy2_ = sum((y2[i]*om_[i] for i in range(n)), Matrix.zeros(2, 2))
    assert zero((k + Wy2_*(r2*v) + theta2*a_perp) - (k + Wy2*(r2*v) + theta2*a_perp))
    # the distinguished key moves by exactly -tau <x, y> (v_perp . h) a_perp
    Wy = sum((y[i]*om[i] for i in range(n)), Matrix.zeros(2, 2)); Wy_ = sum((y[i]*om_[i] for i in range(n)), Matrix.zeros(2, 2))
    xy = sum(x[i]*y[i] for i in range(n))
    assert zero((k + Wy_*h) - (k + Wy*h) + tau*xy*(v_perp.T*h)[0]*a_perp)
    print(f"[2] the translation u + tau L, omega_i - x_i tau L (n = {n}): public key, challenge and other keys fixed;")
    print("    the distinguished key moves by -tau <x,y> (v_perp . h) a_perp")

# ---- [3] the middle step is an exact equality of views ----
def middle_step(q: int = 3) -> None:
    n = 2
    # any a, v allowed by D (all coordinates non-zero, a.v != 0), any k, any admissible x, y
    a, v = next((a, v) for a, v in itertools.product(itertools.product(range(1, q), repeat=2), repeat=2) if dot(a, v, q))
    k = (2, 1)
    a_perp, v_perp = J(a), J(v)
    x, y = next((x, y) for x, y in itertools.product(itertools.product(range(q), repeat=n), repeat=2)
                if sum(xi*yi for xi, yi in zip(x, y)) % q)
    y_other = (2, 1)
    h = next(h for h in itertools.product(range(q), repeat=2) if dot(v_perp, h, q))      # outside span(v)
    c = next(c for c in itertools.product(range(q), repeat=2) if dot(a_perp, c, q))      # outside span(a)
    r_other, theta_other = 2, 1                         # an earlier semi-functional key and a later ordinary one
    def view(u, w1, w2, theta):
        om = (w1, w2)
        Wy_h = tuple(sum(y[i]*mv(om[i], h, q)[j] for i in range(n)) % q for j in range(2))
        key = tuple((k[j] + Wy_h[j] + theta*a_perp[j]) % q for j in range(2))
        hv = (r_other*v[0] % q, r_other*v[1] % q)
        Wo = tuple(sum(y_other[i]*mv(om[i], hv, q)[j] for i in range(n)) % q for j in range(2))
        sf = tuple((k[j] + Wo[j] + theta_other*a_perp[j]) % q for j in range(2))
        ordinary = tuple((k[j] + Wo[j]) % q for j in range(2))
        ct = tuple(mtv(tuple((x[i]*u[e] + om[i][e]) % q for e in range(4)), c, q) for i in range(n))
        return (mtv(u, a, q), mtv(w1, a, q), mtv(w2, a, q), key, sf, ordinary, ct)
    views = {theta: Counter() for theta in range(q)}
    for u in itertools.product(range(q), repeat=4):
        for w1 in itertools.product(range(q), repeat=4):
            for w2 in itertools.product(range(q), repeat=4):
                for theta in range(q):
                    views[theta][view(u, w1, w2, theta)] += 1
    assert all(views[theta] == views[0] for theta in range(q))
    print(f"[3] middle step, q = {q}, n = {n}: over all {q**12} matrix coins, the joint view (public images, an earlier")
    print("    semi-functional key, a later ordinary key, the challenge, the distinguished key) has the same")
    print("    distribution for every mask theta")

def middle_step_needs_its_conditions(q: int = 3) -> None:
    """The two hypotheses of the middle step are both needed. The view has one other, ordinary
    key in it: with the distinguished key alone, a mask on it can be absorbed even when h is on
    the line of v, by a translation that would move every other key."""
    n = 1
    a, v = next((a, v) for a, v in itertools.product(itertools.product(range(1, q), repeat=2), repeat=2) if dot(a, v, q))
    a_perp, v_perp = J(a), J(v)
    k = (2, 1)
    c = next(c for c in itertools.product(range(q), repeat=2) if dot(a_perp, c, q))
    other = (2*v[0] % q, 2*v[1] % q)                    # an ordinary key for y' = 1, with r' = 2
    def distribution(x, y, h, theta):
        out = Counter()
        for u in itertools.product(range(q), repeat=4):
            for w in itertools.product(range(q), repeat=4):
                Wh, Wo = mv(w, h, q), mv(w, other, q)
                key = tuple((k[j] + y*Wh[j] + theta*a_perp[j]) % q for j in range(2))
                ordinary = tuple((k[j] + Wo[j]) % q for j in range(2))
                ct = mtv(tuple((x*u[e] + w[e]) % q for e in range(4)), c, q)
                out[(mtv(u, a, q), mtv(w, a, q), key, ordinary, ct)] += 1
        return out
    h_out = next(h for h in itertools.product(range(q), repeat=2) if dot(v_perp, h, q))
    h_in = (v[0], v[1])
    assert distribution(1, 1, h_out, 1) == distribution(1, 1, h_out, 0)         # admissible, h outside the line: equal
    assert distribution(0, 1, h_out, 1) != distribution(0, 1, h_out, 0)         # <x, y> = 0: the mask shows
    assert distribution(1, 1, h_in, 1) != distribution(1, 1, h_in, 0)           # h on the line of v: the mask shows
    print("    and it fails, as it should, when <x, y> = 0, or when h is on the line of v and another key is in view")

def middle_step_adaptive(q: int = 3) -> None:
    """The case the appendix argues by a bijection on coins: the distinguished key is issued
    BEFORE the challenge, and the adversary picks the challenge attribute from what it saw.
    Here it picks x from the key reply and from the public key, among the admissible ones."""
    a, v = next((a, v) for a, v in itertools.product(itertools.product(range(1, q), repeat=2), repeat=2) if dot(a, v, q))
    a_perp, v_perp = J(a), J(v)
    k = (2, 1)
    c = next(c for c in itertools.product(range(q), repeat=2) if dot(a_perp, c, q))
    h = next(h for h in itertools.product(range(q), repeat=2) if dot(v_perp, h, q))
    other = (2*v[0] % q, 2*v[1] % q)
    y = 1
    strategies = {
        "x from the key reply": lambda ua, wa, key: 1 + (key[0] + 2*key[1]) % 2,
        "x from the key reply and the public key": lambda ua, wa, key: 1 + (key[0]*ua[1] + wa[0] + key[1]) % 2,
    }
    for name, choose in strategies.items():
        views = {}
        for theta in range(q):
            out = Counter()
            for u in itertools.product(range(q), repeat=4):
                ua = mtv(u, a, q)
                for w in itertools.product(range(q), repeat=4):
                    wa = mtv(w, a, q)
                    Wh, Wo = mv(w, h, q), mv(w, other, q)
                    key = tuple((k[j] + y*Wh[j] + theta*a_perp[j]) % q for j in range(2))
                    x = choose(ua, wa, key)                         # 1 or 2: both admissible with y = 1
                    ct = mtv(tuple((x*u[e] + w[e]) % q for e in range(4)), c, q)
                    later = tuple((k[j] + Wo[j]) % q for j in range(2))     # an ordinary key after the challenge
                    out[(ua, wa, key, x, ct, later)] += 1
            views[theta] = out
        assert all(views[theta] == views[0] for theta in range(q)), name
    print(f"[3b] the same with the key issued BEFORE the challenge and x chosen from what the adversary saw (q = {q}, n = 1,")
    print("    two strategies): the whole transcript has the same distribution for every mask theta")

# ---- [4] the final experiment does not depend on the challenge bit ----
def final_experiment(q: int = 3) -> None:
    a, v = next((a, v) for a, v in itertools.product(itertools.product(range(1, q), repeat=2), repeat=2) if dot(a, v, q))
    a_perp = J(a)
    c = next(c for c in itertools.product(range(q), repeat=2) if dot(a_perp, c, q))
    y = 1                                               # n = 1: admissible for every non-zero x
    def distribution(x, m):
        out = Counter()
        for u in itertools.product(range(q), repeat=4):
            ua = mtv(u, a, q)
            for w in itertools.product(range(q), repeat=4):
                wa = mtv(w, a, q)
                ct = mtv(tuple((x*u[e] + w[e]) % q for e in range(4)), c, q)
                for k in itertools.product(range(q), repeat=2):
                    T, mask = dot(k, a, q), (dot(k, c, q) + m) % q
                    for r in range(q):
                        hv = (r*v[0] % q, r*v[1] % q)
                        Wh = mv(w, hv, q)
                        for theta in range(q):
                            key = (hv, tuple((k[j] + y*Wh[j] + theta*a_perp[j]) % q for j in range(2)))
                            out[(ua, wa, T, key, ct, mask)] += 1
        return out
    base = distribution(1, 0)
    assert all(distribution(x, m) == base for x in (1, 2) for m in range(q))
    print(f"[4] final experiment, q = {q}, n = 1: with the key and the challenge both semi-functional, the joint view")
    print("    (public key with T, the key, the challenge, the masked message) is the same for every x and message")

# ---- [5] what each simulator can form ----
def embeddings() -> None:
    d, z, lam, f, mu, r = symbols('d z lam f mu r')
    a = Matrix([lam*d, lam]); c_real = Matrix([lam*d*z, lam*z])
    assert expand((c_real - z*a)[0]) == 0 and expand((c_real - z*a)[1]) == 0            # t = d z gives c = z a
    v = Matrix([mu*f, mu]); h_real = Matrix([mu*f*r, mu*r])
    assert expand((h_real - r*v)[0]) == 0 and expand((h_real - r*v)[1]) == 0            # t = f r gives h = r v
    assert expand((a.T*v)[0] - lam*mu*(d*f + 1)) == 0                                   # the test is d f + 1 != 0
    print("[5] the embeddings: a = lam (d, 1), c = lam (t, z) is z a when t = d z; v = mu (f, 1), h = mu (t, r) is r v")
    print("    when t = f r; and a . v = lam mu (d f + 1), so both reductions abort on the same event")

if __name__ == "__main__":
    probabilities()
    translation()
    middle_step()
    middle_step_needs_its_conditions()
    middle_step_adaptive()
    final_experiment()
    embeddings()
