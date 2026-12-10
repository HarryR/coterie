#!/usr/bin/python3
# Can the broadcast move from G2 to G1? Three ways to try it, on the generic-group relation
# finder of testability.py (same limits: one concrete instance, generic attacks only).
#
#   A. Move PART of what is public to G1, keys as they are (hidden randomness, in G1).
#   B. Move ALL of it, keys in G2: the paper's own orientation. Nothing to find, it is the
#      current scheme with the group names exchanged; one check is run for completeness.
#   C. Move all of it and keep the issuer out of G2 by handing out keys as SCALARS.
#      Decryption then needs no pairing at all, and the base layer lives in G1 only.
#
#   D. Leave keys, public key and ciphertext alone and move only the per-bit commitments:
#      their sum stays in G2 (it is all the blinded-key check uses), one Pedersen commitment
#      per bit goes to G1. The whole broadcast, same four questions as testability.py.
#      This one was adopted (flow_zipe.py), and is now what testability.py checks by default.
#
# In C the adversary knows scalars that depend on the master secret. They are modelled by
# fixing them once and sampling the master secret conditioned on them, so that "a relation
# with coefficients depending on the known scalars" is again a relation with constant
# coefficients, which is what the finder looks for.
import random
from testability import P, World, inv, setup, keygen, encrypt, scale, flat, named, compare, subtree_vector, broadcast

Vec = list[int]

# ---------------- A: partial moves ----------------

def split_ciphertext(x_by_world: list[Vec]) -> list[World]:
    """C_0 and A stay in G2 (C_0 has to meet K_1 in G1). The bulk, C_i with U^T A and W_i^T A,
    goes to G1. That needs K_0 in G2, however the member comes by it. No keys held."""
    def make(x: Vec) -> World:
        def world(rng: random.Random):
            _, mpk = setup(rng, len(x))
            ct, _, _ = encrypt(rng, mpk, x)
            g1 = {'g1': 1} | named('mpk', dict(UA=mpk['UA'], WA=mpk['WA'])) | named('ct', ct['C'])
            g2 = {'g2': 1} | named('mpk', dict(A=mpk['A'], tau=mpk['tau'])) | named('ct0', ct['C0'])
            return g1, g2, {}
        return world
    return [make(x) for x in x_by_world]

def rerandomised_key(n: int, in_g1: bool) -> list[World]:
    """Two issuers' public keys in G2, as now. World b: rho * mpk_b, placed in G1 or in G2."""
    def make(b: int) -> World:
        def world(rng: random.Random):
            issuers = [setup(rng, n)[1] for _ in range(2)]
            moved = named('mpkx', flat(scale(issuers[b], rng.randrange(1, P))))
            g1 = {'g1': 1} | (moved if in_g1 else {})
            g2 = {'g2': 1} | named('mpk', [flat(m) for m in issuers]) | ({} if in_g1 else moved)
            return g1, g2, {}
        return world
    return [make(0), make(1)]

# ---------------- B: everything exchanged ----------------

def exchanged(x_by_world: list[Vec], key_vectors: list[Vec]) -> list[World]:
    """The paper's orientation: public key and ciphertext in G1, keys in G2."""
    def make(x: Vec) -> World:
        def world(rng: random.Random):
            msk, mpk = setup(rng, len(x))
            keys = [keygen(rng, msk, y) for y in key_vectors]
            ct, _, _ = encrypt(rng, mpk, x)
            g1 = {'g1': 1} | named('mpk', flat(mpk)) | named('ct', [ct['C0'], ct['C']])
            g2 = {'g2': 1} | named('key', [[k['K0'], k['K1']] for k in keys])
            return g1, g2, {}
        return world
    return [make(x) for x in x_by_world]

# ---------------- C: scalar keys, no pairing ----------------
#
# Key for y: scalars k0 (uniform) and k1 = kk + (sum_i y_i W_i) k0.
# Decrypt:   k1 . C_0 - k0 . sum_i y_i C_i  =  s (tau - <x,y> k0^T U^T A),  all in G1.

def random_solution(V: list[Vec], t: Vec, ncols: int, rng: random.Random) -> Vec:
    """A uniformly random w with V w = t mod P. V must have full row rank."""
    rows = [r[:] + [b % P] for r, b in zip(V, t)]
    pivots: list[int] = []
    for c in range(ncols):
        r = len(pivots)
        if r == len(rows):
            break
        p = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        f = inv(rows[r][c])
        rows[r] = [v*f % P for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                g = rows[i][c]
                rows[i] = [(a - g*b) % P for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
    assert len(pivots) == len(rows), "constraints not independent"
    w = [rng.randrange(P) for _ in range(ncols)]
    for row, c in zip(rows, pivots):
        w[c] = (row[ncols] - sum(row[j]*w[j] for j in range(ncols) if j != c)) % P
    return w

def public_key(A: Vec, U: list[Vec], W: list[list[Vec]], kk: Vec):
    tA = lambda M: [(M[0][j]*A[0] + M[1][j]*A[1]) % P for j in (0, 1)]
    return dict(A=A, UA=tA(U), WA=[tA(W_i) for W_i in W], tau=(kk[0]*A[0] + kk[1]*A[1]) % P)

def scalar_decrypt(y: Vec, k0: Vec, k1: Vec, ct) -> int:
    acc = [sum(y_i*C_i[j] for y_i, C_i in zip(y, ct['C'])) % P for j in (0, 1)]
    return (k1[0]*ct['C0'][0] + k1[1]*ct['C0'][1] - k0[0]*acc[0] - k0[1]*acc[1]) % P

def scalar_keys(x_by_world: list[Vec], key_vectors: list[Vec], point: str = "none") -> list[World]:
    """All of the base layer in G1, the adversary holding scalar keys for key_vectors."""
    n = len(x_by_world[0])
    fixed = random.Random(7)
    rv = lambda r: [r.randrange(1, P), r.randrange(1, P)]
    k0 = [rv(fixed) for _ in key_vectors]
    k1 = [rv(fixed) for _ in key_vectors]
    # key j against key 0:  sum_i W_i (y^j_i k0_j - y^0_i k0_0) = k1_j - k1_0, row by row
    V = [[(y[i]*k0[j][c] - key_vectors[0][i]*k0[0][c]) % P for i in range(n) for c in (0, 1)]
         for j, y in enumerate(key_vectors) if j > 0]
    def make(x: Vec, point: str) -> World:
        def world(rng: random.Random):
            A, U = rv(rng), [rv(rng), rv(rng)]
            W: list[list[Vec]] = [[[0, 0], [0, 0]] for _ in range(n)]
            kk = rv(rng)
            for row in (0, 1):
                w = random_solution(V, [k1[j][row] - k1[0][row] for j in range(1, len(k1))], 2*n, rng)
                for i in range(n):
                    W[i][row] = [w[2*i], w[2*i + 1]]
                if key_vectors:
                    kk[row] = (k1[0][row] - sum(y_i*(W_i[row][0]*k0[0][0] + W_i[row][1]*k0[0][1])
                                                for y_i, W_i in zip(key_vectors[0], W))) % P
            mpk = public_key(A, U, W, kk)
            ct, K, s = encrypt(rng, mpk, x)
            for y, a, b in zip(key_vectors, k0, k1):         # the fixed scalars really are keys
                d = sum(x_i*y_i for x_i, y_i in zip(x, y))
                assert scalar_decrypt(y, a, b, ct) == (K - s*d*(a[0]*mpk['UA'][0] + a[1]*mpk['UA'][1])) % P
            g1 = {'g1': 1} | named('mpk', flat(mpk)) | named('ct', [ct['C0'], ct['C']])
            if point != "none":
                g1['point'] = K if point == "real" else rng.randrange(1, P)
            return g1, {'one': 1}, {}
        return world
    if point == "none":
        return [make(x, "none") for x in x_by_world]
    return [make(x_by_world[0], "real"), make(x_by_world[0], "random")]

def pooled_scalar_keys(x: Vec, key_vectors: list[Vec]) -> None:
    """The attack behind the three-key result, written out. None of the keys matches x."""
    rng = random.Random(11)
    rv = lambda: [rng.randrange(1, P), rng.randrange(1, P)]
    n = len(x)
    A, U, kk = rv(), [rv(), rv()], rv()
    W = [[rv(), rv()] for _ in range(n)]
    mpk = public_key(A, U, W, kk)
    ct, K, _ = encrypt(rng, mpk, x)
    d = [sum(a*b for a, b in zip(x, y)) % P for y in key_vectors]
    assert all(d)
    k0 = [rv() for _ in key_vectors]
    k1 = [[(kk[r] + sum(y_i*(W_i[r][0]*a[0] + W_i[r][1]*a[1]) for y_i, W_i in zip(y, W))) % P for r in (0, 1)]
          for y, a in zip(key_vectors, k0)]
    Z = [scalar_decrypt(y, a, b, ct) for y, a, b in zip(key_vectors, k0, k1)]
    assert K not in Z
    # weights with  sum c_j = 1  and  sum c_j d_j k0_j = 0: three equations, three keys
    c = random_solution([[1, 1, 1]] + [[d_j*a[r] % P for d_j, a in zip(d, k0)] for r in (0, 1)], [1, 0, 0], 3, rng)
    assert sum(c_j*Z_j for c_j, Z_j in zip(c, Z)) % P == K
    print("    written out: weights solved from the three k0 and the three <x,y> recover the derived point")

def main() -> None:
    deep, shallow = subtree_vector([0, 0], [True, True]), subtree_vector([0, 0], [True, False])
    m10, m11 = [1, 0, 1], [1, 1, 1]                      # members (1,0), (1,1): in neither subtree
    m01 = [0, 1, 1]                                      # member (0,1): in the shallow one only

    print("--- A: part of the public material moved to G1, keys unchanged ---")
    compare("policy (deep vs shallow), no keys: C_i, U^T A, W_i^T A in G1; C_0, A in G2",
            *split_ciphertext([deep, shallow]), expect_same=False)
    compare("which issuer, no keys: rho*mpk in G1, the issuers' keys in G2",
            *rerandomised_key(3, in_g1=True), expect_same=False)
    compare("control, which issuer, no keys: rho*mpk in G2 as now",
            *rerandomised_key(3, in_g1=False), expect_same=True)

    print("--- B: everything exchanged (public key and ciphertext in G1, keys in G2) ---")
    compare("policy (deep vs shallow), holding two keys that match neither",
            *exchanged([deep, shallow], [m10, m11]), expect_same=True)

    print("--- C: keys as scalars, base layer in G1 only, no pairing ---")
    compare("policy (deep vs shallow), no keys",
            *scalar_keys([deep, shallow], []), expect_same=True)
    compare("policy (deep vs shallow), one key that matches neither",
            *scalar_keys([deep, shallow], [m11]), expect_same=True)
    compare("policy (deep vs shallow), two keys that match neither",
            *scalar_keys([deep, shallow], [m10, m11]), expect_same=True)
    compare("derived point vs random, one key that does not match",
            *scalar_keys([deep], [m11], point="real"), expect_same=True)
    compare("derived point vs random, two keys that do not match",
            *scalar_keys([deep], [m10, m11], point="real"), expect_same=True)
    compare("sanity: derived point vs random, a key that DOES match",
            *scalar_keys([deep], [[0, 0, 1]], point="real"), expect_same=False)
    compare("derived point vs random, THREE keys that do not match",
            *scalar_keys([deep], [m01, m10, m11], point="real"), expect_same=False)
    pooled_scalar_keys(deep, [m01, m10, m11])

    deep3 = subtree_vector([0, 0, 0], [True, True, True])
    shallow3 = subtree_vector([0, 0, 0], [True, True, False])
    outside = [[0, 1, 0, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 1, 0, 1]]      # first two bits are not (0,0)
    compare("policy (deep vs shallow), three id bits, three keys that match neither",
            *scalar_keys([deep3, shallow3], outside[:3]), expect_same=True)
    compare("policy (deep vs shallow), three id bits, FOUR keys that match neither",
            *scalar_keys([deep3, shallow3], outside), expect_same=False)

    print("--- D: whole broadcast, bit commitments in G1, their sum in G2 ---")
    a, b = [0, 0], [0, 1]
    x = subtree_vector(a, [True, False])
    compare("which of two members sent it, adversary holds BOTH their keys",
            *broadcast([a, b], [x, x], [0, 0], [(0, a), (0, b)], bits_in_g1=True), expect_same=True)
    compare("deep vs shallow subtree, adversary holds a key that matches neither",
            *broadcast([a, a], [deep, shallow], [0, 0], [(0, [1, 1])], bits_in_g1=True), expect_same=True)
    compare("which issuer, adversary holds no key from either",
            *broadcast([a, a], [x, x], [0, 1], [], bits_in_g1=True), expect_same=True)
    compare("which issuer, adversary holds a key from one (the accepted leak, unchanged)",
            *broadcast([a, a], [x, x], [0, 1], [(0, [1, 1])], bits_in_g1=True), expect_same=False)

if __name__ == "__main__":
    main()
