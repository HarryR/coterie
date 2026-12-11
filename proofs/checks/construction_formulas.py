#!/usr/bin/python3
# The formulas of the paper's building blocks and construction, with step 1 of the key-secrecy
# reduction and step 5 of restriction soundness, written out from the paper's TEXT with plain
# sympy symbols: they satisfy the paper's own checks. Compared with paper/README.md on 2026-12-12.
# Not covered: the certificate, the tag (it enters only the proof hash) and gauges.
# Does not import the model: every group element is its discrete log, a pairing is a product,
# G_T is written additively (exponents). A pair of points is a 2x1 Matrix of discrete logs.
# Run from the repository root:  make checks
import itertools
from sympy import symbols, Matrix, expand, cancel, zeros

L = 3                      # id bits
n = L + 1

def vec(name): return Matrix(symbols(f'{name}_1 {name}_2'))
def mat(name): return Matrix(2, 2, symbols(f'{name}_11 {name}_12 {name}_21 {name}_22'))
def zero(e): return cancel(expand(e)) == 0
def eq(a, b):
    if isinstance(a, Matrix):
        return all(zero(x) for x in (a - b))
    return zero(a - b)
def pair(Lv, Rv): return (Lv.T * Rv)[0]          # e(L, R) for pairs, as an exponent
def dot(r, R): return (r.T * R)[0]               # r . R

# ---- Base layer: Setup(n) ----
a, v, k = vec('a'), vec('v'), vec('k')
u = mat('u'); om = [mat(f'w{i}') for i in range(1, n + 1)]
A = a
U = u.T * a
W = [om_i.T * a for om_i in om]                  # W[0] is W_1
T = (k.T * a)[0]
mpk = (A, U, W, T)

# ---- Base layer: KeyGen(msk, y) ----
def keygen(y, r):
    K0 = v * r
    sw = zeros(2, 2)
    for y_i, om_i in zip(y, om): sw += y_i * om_i
    K1 = k + sw * v * r
    return (list(y), K0, K1)

# ---- Base layer: Enc(mpk, x; s) ----
def enc(mpk, x, s):
    A, U, W, T = mpk
    C0 = s * A
    C = [s * (x_i * U + W_i) for x_i, W_i in zip(x, W)]
    return (C0, C), s * T                        # K = e(G1, T)^s

# ---- Base layer: Dec(sk, ct) ----
def dec(sk, ct):
    y, K0, K1 = sk
    C0, C = ct
    Cy = zeros(2, 1)
    for y_i, C_i in zip(y, C): Cy += y_i * C_i
    return pair(K1, C0) + pair(K0, -Cy)

# ---- A key can be checked against the public key: (KeyEq) ----
def keyeq(mpk, sk):
    A, U, W, T = mpk
    y, K0, K1 = sk
    Wy = zeros(2, 1)
    for y_i, W_i in zip(y, W): Wy += y_i * W_i
    return eq(pair(K1, A), T + pair(K0, Wy))

# ---- Encoding a subtree: Encode(b, j) ----
def encode(b, j):
    x = [(1 - 2 * b[i]) if i < j else 0 for i in range(L)]
    return x + [sum(b[i] for i in range(j))]

r = symbols('r')
ok = {}

# (KeyEq) for a key from KeyGen, for every id
ids = list(itertools.product([0, 1], repeat=L))
ok['KeyEq for every Issue(b)'] = all(keyeq(mpk, keygen(list(b) + [1], r)) for b in ids)
# preserved under scaling the whole public key
rho = symbols('rho')
mpk_rho = (rho * A, rho * U, [rho * W_i for W_i in W], rho * T)
ok['KeyEq against [rho]mpk'] = all(keyeq(mpk_rho, keygen(list(b) + [1], r)) for b in ids)

# Dec returns K iff <x, y> = 0; and <x, y'> = number of mismatching pinned bits
s0 = symbols('s0')
res1 = res2 = True
for b in ids:
    for j in range(L + 1):
        x = encode(b, j)
        ct, K = enc(mpk, x, s0)
        for b2 in ids:
            y2 = list(b2) + [1]
            ip = sum(xi * yi for xi, yi in zip(x, y2))
            res1 &= ip == sum(b[i] != b2[i] for i in range(j))
            res2 &= eq(dec(keygen(y2, r), ct), K) == (ip == 0)
ok['<x,y\'> = #mismatches on pinned bits'] = res1
ok['Dec = K iff <x,y> = 0'] = res2

# ---- Broadcast, Check and statements (a)-(e), for every sender and depth ----
z = symbols('z')
d0, d1, mu = vec('d0'), vec('d1'), vec('mu')
t = symbols(f't_1:{L + 1}')
h = symbols('h')                                   # log of H
names = ['V2', 'S = f.A\' + g.(W_n\' + P)', '(a)', '(b) Q_i', '(d)', '(e) per bit',
         "e(G1,T')^s = K", 'ct = Enc(mpk, x; z)', 'restriction soundness step 5 unblinds to (K0, K1)', 'restriction soundness step 5 KeyEq',
         'key secrecy step 1 simulated S passes V2']
res = {nm: True for nm in names}
for b in ids:
    y = list(b) + [1]
    sk = keygen(y, r)
    _, K0, K1 = sk
    for j in range(L + 1):
        x = encode(b, j)
        K = z * T                                  # step 2, K = e(G1, T)^z ; rho symbolic
        Ap, Up, Wp, Tp = mpk_rho                   # step 3
        s = z / rho                                # step 4
        C0 = s * Ap
        C = [s * (x[i] * Up + Wp[i]) for i in range(n)]
        # step 5
        K0p = K0 + d0
        P = zeros(2, 1)
        for i in range(L): P += b[i] * Wp[i]
        P += Matrix([mu[0] * Ap[0], mu[1] * Ap[0]])
        Q = [b[i] + t[i] * h for i in range(L)]
        K1p = K1 + d1 + Matrix([mu[0] * K0p[0] + mu[1] * K0p[1], 0])
        S = dot(d1, Ap)
        for i in range(n): S -= y[i] * dot(d0, Wp[i])
        f = Matrix([d1[0] + dot(d0, mu), d1[1]])
        g = -d0
        Wn_P = Wp[n - 1] + P
        # (V2)
        res['V2'] &= eq(pair(K1p, Ap), Tp + S + pair(K0p, Wn_P))
        # (c)
        res['S = f.A\' + g.(W_n\' + P)'] &= eq(S, dot(f, Ap) + dot(g, Wn_P))
        # (a)
        res['(a)'] &= eq(C0, s * Ap)
        # (b), Q part (P part is the definition)
        res['(b) Q_i'] &= all(eq(Q[i], b[i] + t[i] * h) for i in range(L))
        # (d)
        lhs = C[n - 1]
        for i in range(L): lhs += b[i] * C[i]
        rhs = s * Wn_P - Matrix([mu[0] * C0[0], mu[1] * C0[0]])
        res['(d)'] &= eq(lhs, rhs)
        # (e): for each id bit i = 1..l, one branch holds
        def dc(i): return eq(C[i], s * Wp[i])
        good = True
        for i in range(L):
            p0 = eq(C[i], s * (Wp[i] + Up)) and eq(Q[i], t[i] * h)
            p1 = eq(C[i], s * (Wp[i] - Up)) and eq(Q[i] - 1, t[i] * h)
            third = dc(i) and (dc(i + 1) if i + 1 < L else True)
            good &= p0 or p1 or third
        res['(e) per bit'] &= good
        # e(G1, T')^s = K, and ct is Enc(mpk, x; z)
        res["e(G1,T')^s = K"] &= eq(s * Tp, K)
        ct_z, _ = enc(mpk, x, z)
        res['ct = Enc(mpk, x; z)'] &= eq(ct_z[0], C0) and all(eq(c1, c2) for c1, c2 in zip(ct_z[1], C))
        # restriction soundness step 5
        K0u = K0p + g
        K1u = K1p - f - Matrix([mu[0] * K0u[0] + mu[1] * K0u[1], 0])
        res['restriction soundness step 5 unblinds to (K0, K1)'] &= eq(K0u, K0) and eq(K1u, K1)
        res['restriction soundness step 5 KeyEq'] &= keyeq(mpk_rho, (y, K0u, K1u))
        # key secrecy step 1
        k0s, k1s = vec('kk0'), vec('kk1')
        Ps = Matrix(symbols('p_1 p_2'))
        Ss = dot(k1s, Ap) - Tp - dot(k0s, Wp[n - 1] + Ps)
        res['key secrecy step 1 simulated S passes V2'] &= eq(pair(k1s, Ap), Tp + Ss + pair(k0s, Wp[n - 1] + Ps))
ok.update(res)

# (e) rejects an honest encoding with a non-prefix mask (the code's subtree_vector takes masks)
rej = True
s1 = symbols('s1')
for b in ids:
    for mask in itertools.product([True, False], repeat=L):
        prefix = all(mask[i] or not mask[i + 1] for i in range(L - 1))
        x = [(1 - 2 * b[i]) if mask[i] else 0 for i in range(L)] + [sum(b[i] for i in range(L) if mask[i])]
        C = [s1 * (x[i] * U + W[i]) for i in range(n)]
        def dc(i): return eq(C[i], s1 * W[i])
        good = all(eq(C[i], s1 * (W[i] + U)) or eq(C[i], s1 * (W[i] - U)) or (dc(i) and (dc(i + 1) if i + 1 < L else True))
                   for i in range(L))
        rej &= good == prefix
ok['(e) holds iff the mask is a prefix'] = rej

for nm, v_ in ok.items():
    print(f"{'ok  ' if v_ else 'FAIL'} {nm}")
assert all(ok.values())
