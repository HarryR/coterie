#!/usr/bin/python3
# The last step of the recipient-privacy proposition (paper/README.md#policy-scope).
# With the challenge vector c off the line of a, there is a matrix D with D^T a = 0 and
# D^T c = u^T c, and translating omega_i by (x0_i - x1_i) D turns a challenge for x0 into one
# for x1 while leaving alone everything a coalition that reads both (or neither) can see.
#   [1] the identities, symbolically, for general n
#   [2] exact equality of the coalition's view for x0 and x1, q = 3, n = 2, over all matrices
#   [3] that it fails for a credential that reads one target and not the other
# Run from the repository root:  make checks
import itertools
from collections import Counter
from sympy import Matrix, expand, simplify, symbols

def identities(n: int = 3) -> None:
    a = Matrix(symbols('a1 a2')); c = Matrix(symbols('c1 c2')); k = Matrix(symbols('k1 k2'))
    v = Matrix(symbols('v1 v2')); r, theta = symbols('r theta')
    u = Matrix(2, 2, symbols('u1:5')); om = [Matrix(2, 2, symbols(f'w{i}_1:5')) for i in range(n)]
    x0 = symbols(f'x1:{n + 1}'); x1 = symbols(f'xx1:{n + 1}'); y = symbols(f'y1:{n + 1}')
    B = a.row_join(c)                                   # (a, c) is a basis
    D = (Matrix.zeros(2, 1).row_join(u.T*c) * B.inv()).T    # D^T a = 0, D^T c = u^T c
    zero = lambda m: all(simplify(e) == 0 for e in m)
    assert zero(D.T*a) and zero(D.T*c - u.T*c)
    om_ = [om[i] + (x0[i] - x1[i])*D for i in range(n)]
    assert all(zero(om_[i].T*a - om[i].T*a) for i in range(n))                          # public projections
    assert all(zero((x1[i]*u + om_[i]).T*c - (x0[i]*u + om[i]).T*c) for i in range(n))  # x1 under the new = x0 under the old
    h = r*v
    Wy = sum((y[i]*om[i] for i in range(n)), Matrix.zeros(2, 2)); Wy_ = sum((y[i]*om_[i] for i in range(n)), Matrix.zeros(2, 2))
    change = (Wy_ - Wy)*h
    assert simplify((a.T*change)[0]) == 0                                               # the change is along J a
    diff = sum((x0[i] - x1[i])*y[i] for i in range(n))
    assert zero(change - diff*D*h)                                                      # and vanishes when <x0 - x1, y> = 0
    print(f"[1] D exists and the translation omega_i + (x0_i - x1_i) D (n = {n}) fixes the public projections, maps the")
    print("    challenge for x0 to the challenge for x1, and moves a key by <x0 - x1, y> D h, which is along J a")

def J(h): return (h[1], -h[0])
def dot(a, b, q): return (a[0]*b[0] + a[1]*b[1]) % q
def mv(m, v, q): return ((m[0]*v[0] + m[1]*v[1]) % q, (m[2]*v[0] + m[3]*v[1]) % q)
def mtv(m, v, q): return ((m[0]*v[0] + m[2]*v[1]) % q, (m[1]*v[0] + m[3]*v[1]) % q)

def views(q: int = 3) -> None:
    n = 2
    a, v = next((a, v) for a, v in itertools.product(itertools.product(range(1, q), repeat=2), repeat=2) if dot(a, v, q))
    a_perp = J(a)
    c = next(c for c in itertools.product(range(q), repeat=2) if dot(a_perp, c, q))
    k, u = (2, 1), (1, 2, 0, 1)
    x0, x1 = (1, 0), (2, 0)
    reads_both, misses_both, reads_one = (0, 1), (1, 1), None
    hv = (2*v[0] % q, 2*v[1] % q)
    def view(x, w1, w2, theta, extra):
        om = (w1, w2)
        def second(y, mask):
            Wh = tuple(sum(y[i]*mv(om[i], hv, q)[j] for i in range(n)) % q for j in range(2))
            return tuple((k[j] + Wh[j] + mask*a_perp[j]) % q for j in range(2))
        ct = tuple(mtv(tuple((x[i]*u[e] + om[i][e]) % q for e in range(4)), c, q) for i in range(n))
        out = (mtv(w1, a, q), mtv(w2, a, q), ct, dot(k, c, q), second(reads_both, 0), second(misses_both, theta))
        return out + ((second(extra, 0),) if extra else ())
    def distribution(x, extra=None):
        out = Counter()
        for w1 in itertools.product(range(q), repeat=4):
            for w2 in itertools.product(range(q), repeat=4):
                for theta in range(q):
                    out[view(x, w1, w2, theta, extra)] += 1
        return out
    for y in (reads_both, misses_both):
        assert (sum(a_*b_ for a_, b_ in zip(x0, y)) % q == 0) == (sum(a_*b_ for a_, b_ in zip(x1, y)) % q == 0)
    assert distribution(x0) == distribution(x1)
    print(f"[2] q = {q}, n = {n}: the view of a coalition with one ordinary key that reads both targets and one")
    print("    semi-functional key that reads neither (public projections, challenge, K, both keys) is the same for x0 and x1")
    # [3] a credential with different outcomes, kept ordinary: here x0 = (1, 0), x1 = (0, 1), y = (0, 1)
    x0b, x1b, y_one = (1, 0), (0, 1), (0, 1)
    assert sum(a_*b_ for a_, b_ in zip(x0b, y_one)) % q == 0 and sum(a_*b_ for a_, b_ in zip(x1b, y_one)) % q != 0
    def distribution_one(x):
        out = Counter()
        for w1 in itertools.product(range(q), repeat=4):
            for w2 in itertools.product(range(q), repeat=4):
                om = (w1, w2)
                Wh = tuple(sum(y_one[i]*mv(om[i], hv, q)[j] for i in range(n)) % q for j in range(2))
                key = tuple((k[j] + Wh[j]) % q for j in range(2))
                ct = tuple(mtv(tuple((x[i]*u[e] + om[i][e]) % q for e in range(4)), c, q) for i in range(n))
                out[(mtv(w1, a, q), mtv(w2, a, q), ct, dot(k, c, q), key)] += 1
        return out
    assert distribution_one(x0b) != distribution_one(x1b)
    print("[3] and it differs, as it should, for an ordinary key that reads one target and not the other")

if __name__ == "__main__":
    identities()
    views()
