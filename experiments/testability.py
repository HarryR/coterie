#!/usr/bin/python3
# What can be TESTED in GT? A mechanical check of the two changes made to the 2015/409 scheme
# in zipe.py: the group swap, and tau in G2 where the paper has an element of GT.
#
# A generic adversary can only do this: take linear combinations of the G1 elements it holds,
# of the G2 elements it holds, pair them, combine with the GT elements it holds, and see
# whether the result is the identity. So what it can learn is exactly the set of linear
# relations among
#       { (G1 element) x (G2 element) }  and  { GT elements }
# viewed as polynomials in the secrets. Two worlds are distinguishable by such tests iff
# those sets of relations differ.
#
# The relations are found numerically: every world is evaluated at many random points mod a
# prime, and the linear relations among the columns of that table are (with overwhelming
# probability) the polynomial relations. No sympy, so it is fast enough to include the whole
# broadcast.
#
# Limits. This is the generic-group view of ONE concrete instance: fixed vector length, fixed
# vectors, a fixed set of keys in the adversary's hands. It finds testability of the kind
# that broke c2. It is not the paper's proof, and says nothing about a non-generic attack.
import random
from typing import Callable
import numpy as np

P = 2_147_483_647           # 2^31 - 1, so products fit in int64
World = Callable[[random.Random], tuple[dict[str, int], dict[str, int], dict[str, int]]]

def inv(a: int) -> int: return pow(a, P - 2, P)

# ---------------- the scheme, on discrete logs mod P ----------------

def setup(rng: random.Random, n: int):
    rv = lambda: [rng.randrange(1, P), rng.randrange(1, P)]
    A, B, kk = rv(), rv(), rv()
    U = [rv(), rv()]
    W = [[rv(), rv()] for _ in range(n)]
    tA = lambda M: [(M[0][j]*A[0] + M[1][j]*A[1]) % P for j in (0, 1)]      # M^T A
    mpk = dict(A=A, UA=tA(U), WA=[tA(W_i) for W_i in W], tau=(kk[0]*A[0] + kk[1]*A[1]) % P)
    return dict(kk=kk, B=B, W=W), mpk

def keygen(rng: random.Random, msk, y: list[int]):
    r = rng.randrange(1, P)
    Br = [msk['B'][0]*r % P, msk['B'][1]*r % P]
    yW = [[sum(y_i*W_i[j][k] for y_i, W_i in zip(y, msk['W'])) % P for k in (0, 1)] for j in (0, 1)]
    K1 = [(msk['kk'][j] + yW[j][0]*Br[0] + yW[j][1]*Br[1]) % P for j in (0, 1)]
    return dict(y=y, K0=Br, K1=K1)

def scale(mpk, rho: int):
    s = lambda v: [x*rho % P for x in v]
    return dict(A=s(mpk['A']), UA=s(mpk['UA']), WA=[s(w) for w in mpk['WA']], tau=mpk['tau']*rho % P)

def encrypt(rng: random.Random, mpk, x: list[int]):
    s = rng.randrange(1, P)
    C0 = [s*a % P for a in mpk['A']]
    C = [[s*(x_i*mpk['UA'][j] + WA_i[j]) % P for j in (0, 1)] for x_i, WA_i in zip(x, mpk['WA'])]
    return dict(C0=C0, C=C), s*mpk['tau'] % P, s

def decrypt(key, ct) -> int:
    acc = [sum(-y_i*C_i[j] for y_i, C_i in zip(key['y'], ct['C'])) % P for j in (0, 1)]
    return (key['K1'][0]*ct['C0'][0] + key['K1'][1]*ct['C0'][1] + key['K0'][0]*acc[0] + key['K0'][1]*acc[1]) % P

def flat(mpk) -> list[int]:
    return mpk['A'] + mpk['UA'] + [e for w in mpk['WA'] for e in w] + [mpk['tau']]

def blind(rng: random.Random, mpk, key, bits: list[int]):
    d0 = [rng.randrange(P), rng.randrange(P)]
    d1 = [rng.randrange(P), rng.randrange(P)]
    m = [[rng.randrange(P), rng.randrange(P)] for _ in bits]
    mu = [sum(m_i[0] for m_i in m) % P, sum(m_i[1] for m_i in m) % P]
    K0 = [(key['K0'][j] + d0[j]) % P for j in (0, 1)]
    K1 = [(key['K1'][0] + d1[0] + K0[0]*mu[0] + K0[1]*mu[1]) % P, (key['K1'][1] + d1[1]) % P]
    Pc = [[(b_i*WA_i[j] + m_i[j]*mpk['A'][0]) % P for j in (0, 1)] for b_i, WA_i, m_i in zip(bits, mpk['WA'], m)]
    y = bits + [1]
    S = (d1[0]*mpk['A'][0] + d1[1]*mpk['A'][1]
         - sum(y_i*(d0[0]*WA_i[0] + d0[1]*WA_i[1]) for y_i, WA_i in zip(y, mpk['WA']))) % P
    return dict(K0=K0, K1=K1, P=Pc, S=S)

def blind_check(mpk, shown) -> bool:
    Y = [(mpk['WA'][-1][j] + sum(P_i[j] for P_i in shown['P'])) % P for j in (0, 1)]
    lhs = shown['K1'][0]*mpk['A'][0] + shown['K1'][1]*mpk['A'][1]
    rhs = mpk['tau'] + shown['S'] + shown['K0'][0]*Y[0] + shown['K0'][1]*Y[1]
    return (lhs - rhs) % P == 0

def cert_sign(rng: random.Random, ask: list[int], M: list[int]):
    y = rng.randrange(1, P)
    return dict(Z=y*sum(a*m for a, m in zip(ask, M)) % P, Y1=inv(y), Y2=inv(y))

def cert_adapt(rng: random.Random, cert, rho: int):
    psi = rng.randrange(1, P)
    return dict(Z=cert['Z']*psi*rho % P, Y1=cert['Y1']*inv(psi) % P, Y2=cert['Y2']*inv(psi) % P)

def subtree_vector(sender: list[int], pinned: list[bool]) -> list[int]:
    return [(1 - 2*b) if p else 0 for b, p in zip(sender, pinned)] + [sum(b for b, p in zip(sender, pinned) if p)]

def selftest() -> None:
    rng = random.Random(1)
    msk, mpk = setup(rng, 3)
    mpk2 = scale(mpk, rng.randrange(1, P))
    key = keygen(rng, msk, [0, 1, 1])
    ct, K, _ = encrypt(rng, mpk2, subtree_vector([0, 1], [True, False]))
    assert decrypt(key, ct) == K
    ct, K, _ = encrypt(rng, mpk2, subtree_vector([1, 1], [True, False]))
    assert decrypt(key, ct) != K
    assert blind_check(mpk2, blind(rng, mpk2, key, [0, 1]))

# ---------------- the relation finder ----------------

def row_space(M: np.ndarray) -> np.ndarray:
    """Reduced row echelon form mod P, zero rows dropped. Canonical for the row space."""
    M = M.copy() % P
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        piv = np.nonzero(M[r:, c])[0]
        if piv.size == 0:
            continue
        p = r + int(piv[0])
        if p != r:
            M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * inv(int(M[r, c]))) % P
        f = M[:, c].copy()
        f[r] = 0
        nz = np.nonzero(f)[0]
        if nz.size:
            M[nz] = (M[nz] - f[nz, None] * M[r][None, :]) % P
        r += 1
    return M[:r]

def table(world: World, seed: int) -> tuple[np.ndarray, int]:
    rng = random.Random(seed)
    rows = []
    width = 0
    while len(rows) < width + 24 or not rows:
        g1, g2, gt = world(rng)
        a = np.array(list(g1.values()), dtype=np.int64)
        b = np.array(list(g2.values()), dtype=np.int64)
        row = np.concatenate([(np.outer(a, b) % P).ravel(), np.array(list(gt.values()), dtype=np.int64)])
        width = row.size
        rows.append(row)
    return np.array(rows, dtype=np.int64), width

def compare(name: str, w0: World, w1: World, expect_same: bool) -> None:
    M0, width = table(w0, 100)
    M1, _ = table(w1, 200)
    R0, R1 = row_space(M0), row_space(M1)
    same = R0.shape == R1.shape and np.array_equal(R0, R1)
    verdict = "same relations" if same else "DIFFERENT relations (testable)"
    print(f"{name}\n    {width} testable products, {width - R0.shape[0]} / {width - R1.shape[0]} relations: {verdict}")
    assert same == expect_same, name

def relations(world: World) -> int:
    M, width = table(world, 300)
    return width - row_space(M).shape[0]

# ---------------- the experiments ----------------

def named(prefix: str, values) -> dict[str, int]:
    out: dict[str, int] = {}
    def walk(p: str, v) -> None:
        if isinstance(v, dict):
            for k, x in v.items():
                walk(f"{p}.{k}", x)
        elif isinstance(v, (list, tuple)):
            for i, x in enumerate(v):
                walk(f"{p}.{i}", x)
        else:
            out[p] = v % P
    walk(prefix, values)
    return out

def bare(x_by_world: list[list[int]], key_vectors: list[list[int]], *, tau_in_g2: bool = True,
         mpk_also_in_g1: bool = False, point: str = "none") -> list[World]:
    """The base scheme alone. point: 'none', or 'real'/'random' to hand the adversary a GT element
    that is the derived point or an unrelated one."""
    def make(x: list[int], point: str) -> World:
        def world(rng: random.Random):
            msk, mpk = setup(rng, len(x))
            keys = [keygen(rng, msk, y) for y in key_vectors]
            ct, K, _ = encrypt(rng, mpk, x)
            g1 = {'g1': 1}
            g2 = {'g2': 1}
            gt: dict[str, int] = {}
            pub = dict(A=mpk['A'], UA=mpk['UA'], WA=mpk['WA'])
            g2 |= named('mpk', pub)
            if tau_in_g2:
                g2['tau'] = mpk['tau']
            else:
                gt['T'] = mpk['tau']                     # the paper's e(g1,g2)^(kk^T A)
            if mpk_also_in_g1:
                g1 |= named('mpk_in_g1', pub)
            g1 |= named('key', [[k['K0'], k['K1']] for k in keys])
            g2 |= named('ct', [ct['C0'], ct['C']])
            if point != "none":
                gt['point'] = K if point == "real" else rng.randrange(1, P)
            return g1, g2, gt
        return world
    if point == "none":
        return [make(x, "none") for x in x_by_world]
    return [make(x_by_world[0], "real"), make(x_by_world[0], "random")]

def broadcast(senders: list[list[int]], x: list[list[int]], issuer_of_world: list[int],
              adversary_keys: list[tuple[int, list[int]]], *, bits_in_g1: bool = True,
              recipient: bool = False) -> list[World]:
    """The whole broadcast of flow_zipe.py: two certified issuers, the public keys and
    certificates, rho*mpk with its adapted certificate, the ciphertext and the blinded key.
    World b: sender senders[b] of issuer issuer_of_world[b] encrypts x[b].
    bits_in_g1 (the scheme as it is): the key's bits are committed as one sum in G2 and one
    Pedersen commitment per bit in G1, on a second base H unrelated to the scheme. False gives
    the earlier layout, one commitment per bit in G2, kept for comparison.
    recipient: the adversary is handed the derived point and rho, which in the scheme is a
    hash of that point: what a key holder who can decrypt has. A known scalar is modelled as
    a constant."""
    l = len(senders[0])
    def make(b: int) -> World:
        def world(rng: random.Random):
            ask = [rng.randrange(1, P) for _ in range(2*(l + 1) + 5)]
            issuers = [setup(rng, l + 1) for _ in range(2)]
            certs = [cert_sign(rng, ask, flat(mpk)) for _, mpk in issuers]
            held = [keygen(rng, issuers[i][0], bits + [1]) for i, bits in adversary_keys]
            msk, mpk = issuers[issuer_of_world[b]]
            key = keygen(rng, msk, senders[b] + [1])
            rho = 1_234_567 if recipient else rng.randrange(1, P)
            mpk2 = scale(mpk, rho)
            cert2 = cert_adapt(rng, certs[issuer_of_world[b]], rho)
            ct, K, _ = encrypt(rng, mpk2, x[b])
            shown = blind(rng, mpk2, key, senders[b])
            assert blind_check(mpk2, shown)
            g1 = {'g1': 1} | named('apk', ask) | named('Y1', [c['Y1'] for c in certs]) | {'Y1x': cert2['Y1']}
            g1 |= named('held', [[k['K0'], k['K1']] for k in held]) | named('shown1', [shown['K0'], shown['K1']])
            g2 = {'g2': 1} | named('mpk', [flat(mpk) for _, mpk in issuers])
            g2 |= named('cert', [[c['Z'], c['Y2']] for c in certs]) | named('mpkx', flat(mpk2))
            g2 |= named('certx', [cert2['Z'], cert2['Y2']]) | named('ct', [ct['C0'], ct['C']])
            if bits_in_g1:
                H = rng.randrange(1, P)
                Y = [(mpk2['WA'][-1][j] + sum(P_i[j] for P_i in shown['P'])) % P for j in (0, 1)]
                g1 |= {'H': H} | named('Q', [(bit + rng.randrange(P)*H) % P for bit in senders[b]])
                g2 |= named('shown2', [Y, shown['S']])
            else:
                g2 |= named('shown2', [shown['P'], shown['S']])
            return g1, g2, ({'point': K} if recipient else {})
        return world
    return [make(0), make(1)]

def main() -> None:
    selftest()
    deep, shallow = subtree_vector([0, 0], [True, True]), subtree_vector([0, 0], [True, False])
    outsider = [1, 1, 1]                                 # member (1,1): matches neither pattern

    print("--- control: the public key ALSO handed out in G1 (a half-done swap) ---")
    compare("policy (deep vs shallow subtree), no keys held",
            *bare([deep, shallow], [], mpk_also_in_g1=True), expect_same=False)

    print("--- the scheme as in zipe.py: fully swapped, tau in G2 ---")
    compare("policy (deep vs shallow subtree), no keys held",
            *bare([deep, shallow], []), expect_same=True)
    compare("policy (deep vs shallow subtree), holding a key that matches neither",
            *bare([deep, shallow], [outsider]), expect_same=True)
    compare("derived point vs a random point, holding a key that does not match",
            *bare([deep], [outsider], point="real"), expect_same=True)
    compare("derived point vs a random point, holding two keys whose SUM would match",
            *bare([[1, -1]], [[1, 0], [0, 1]], point="real"), expect_same=True)
    compare("sanity: derived point vs a random point, holding a key that DOES match",
            *bare([deep], [[0, 0, 1]], point="real"), expect_same=False)

    print("--- tau in G2 against the paper's element in GT ---")
    for keys, label in [([], "no keys"), ([outsider], "one key"), ([outsider, [0, 1, 1]], "two keys")]:
        with_tau = relations(bare([deep], keys)[0])
        with_T = relations(bare([deep], keys, tau_in_g2=False)[0])
        print(f"    {label}: {with_T} relations with the paper's GT element, {with_tau} with tau in G2")
        assert with_tau == with_T
    compare("policy, holding a key that matches neither, paper's form",
            *bare([deep, shallow], [outsider], tau_in_g2=False), expect_same=True)

    print("--- the whole broadcast: public keys, certificates, rho*mpk, ciphertext, blinded key ---")
    a, b = [0, 0], [0, 1]
    x = subtree_vector(a, [True, False])
    assert x == subtree_vector(b, [True, False])
    compare("which of two members sent it, adversary holds BOTH their keys",
            *broadcast([a, b], [x, x], [0, 0], [(0, a), (0, b)]), expect_same=True)
    compare("deep vs shallow subtree, adversary holds a key that matches neither",
            *broadcast([a, a], [deep, shallow], [0, 0], [(0, [1, 1])]), expect_same=True)
    compare("which issuer, adversary holds no key from either",
            *broadcast([a, a], [x, x], [0, 1], []), expect_same=True)
    compare("which issuer, adversary holds a key from one (the accepted leak)",
            *broadcast([a, a], [x, x], [0, 1], [(0, [1, 1])]), expect_same=False)

    print("--- recipients: they hold the derived point, and rho, which is a hash of it ---")
    compare("which of two members sent it, adversary holds both their keys and reads the broadcast",
            *broadcast([a, b], [x, x], [0, 0], [(0, a), (0, b)], recipient=True), expect_same=True)
    s3, r3 = [0, 0, 0], [0, 0, 1]
    depth1, depth2 = subtree_vector(s3, [True, False, False]), subtree_vector(s3, [True, True, False])
    compare("depth 1 vs depth 2, three id bits, adversary is a receiver inside both subtrees",
            *broadcast([s3, s3], [depth1, depth2], [0, 0], [(0, r3)], recipient=True), expect_same=True)
    compare("sanity: depth 2 vs depth 3, same receiver, inside the first only",
            *broadcast([s3, s3], [depth2, subtree_vector(s3, [True, True, True])], [0, 0], [(0, r3)], recipient=True),
            expect_same=False)

if __name__ == "__main__":
    main()
