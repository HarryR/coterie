#!/usr/bin/python3
# The hiding claims on the generic relation finder of experiments/testability.py: sender
# anonymity (paper/README.md#sender-anonymity), issuer hiding (#issuer-hiding) and receivers
# inside the subtree (#target-and-key-secrecy). Generic-group evidence, with controls that show
# what each mask is for; the proofs are in the paper.
# Run from the repository root:  make checks   (or this file with part names as arguments)
#
# Parts:
#   open    sender anonymity, unbounded adversary: knows msk, A, U, rho, every member's r and log H, and
#           opens the blinded key for EVERY member. Each opening exists and is unique.
#   all     sender anonymity on the relation finder, everything except the broadcast's fresh randomness fixed
#           (= known scalars). Two senders, and two broadcasts (same sender vs two senders).
#           Controls: no d0, P's second component unmasked, Q_i without t_i.
#   issuer  issuer hiding against the arbitrator (signing key and original signing randomness known),
#           no key held. One broadcast; and linking two broadcasts (same issuer vs different).
#   recv    hidden target: receivers inside the subtree, l = 3, with the derived point.
import random
import sys
import numpy as np
from testability import (P, inv, setup, keygen, scale, encrypt, flat, cert_sign, cert_adapt,
                         subtree_vector, named, table, row_space, blind_check)

def same(w0, w1) -> tuple[bool, int, int, int]:
    M0, width = table(w0, 100)
    M1, _ = table(w1, 200)
    R0, R1 = row_space(M0), row_space(M1)
    return (R0.shape == R1.shape and np.array_equal(R0, R1)), width, width - R0.shape[0], width - R1.shape[0]

def report(name: str, w0, w1, expect: bool) -> None:
    s, width, r0, r1 = same(w0, w1)
    tag = "same relations" if s else "DIFFERENT relations"
    flag = "" if s == expect else "   <-- UNEXPECTED"
    print(f"  {name}\n      width {width}, relations {r0}/{r1}: {tag}{flag}")

# ---- the blinded key, with switches for the controls ----

def blind(rng, mpk, key, bits, *, no_d0=False, mask2=True):
    d0 = [0, 0] if no_d0 else [rng.randrange(P), rng.randrange(P)]
    d1 = [rng.randrange(P), rng.randrange(P)]
    mu = [rng.randrange(P), rng.randrange(P) if mask2 else 0]
    K0 = [(key['K0'][j] + d0[j]) % P for j in (0, 1)]
    K1 = [(key['K1'][0] + d1[0] + K0[0]*mu[0] + K0[1]*mu[1]) % P, (key['K1'][1] + d1[1]) % P]
    Pc = [(sum(b*WA[j] for b, WA in zip(bits, mpk['WA'])) + mu[j]*mpk['A'][0]) % P for j in (0, 1)]
    y = bits + [1]
    S = (d1[0]*mpk['A'][0] + d1[1]*mpk['A'][1]
         - sum(y_i*(d0[0]*WA[0] + d0[1]*WA[1]) for y_i, WA in zip(y, mpk['WA']))) % P
    shown = dict(K0=K0, K1=K1, P=[Pc], S=S)
    assert blind_check(mpk, shown)
    return shown, dict(d0=d0, d1=d1, mu=mu)

def Y_of(mpk, shown):
    return [(mpk['WA'][-1][j] + shown['P'][0][j]) % P for j in (0, 1)]

# ---------------- open ----------------

def part_open() -> None:
    print("--- open: unbounded adversary opens the blinded key for every member (l = 3) ---")
    rng = random.Random(5)
    l = 3
    msk, mpk = setup(rng, l + 1)
    members = [[(m >> (l - 1 - i)) & 1 for i in range(l)] for m in range(2**l)]
    keys = {tuple(b): keygen(rng, msk, b + [1]) for b in members}
    rho, h = rng.randrange(1, P), rng.randrange(1, P)
    mpk2 = scale(mpk, rho)
    sender = [0, 1, 1]
    shown, _ = blind(rng, mpk2, keys[tuple(sender)], sender)
    Q = [(b + rng.randrange(P)*h) % P for b in sender]
    A1 = mpk2['A'][0]
    for b in members:
        k = keys[tuple(b)]
        y = b + [1]
        d0 = [(shown['K0'][j] - k['K0'][j]) % P for j in (0, 1)]
        off = [sum(bi*WA[j] for bi, WA in zip(b, mpk2['WA'])) % P for j in (0, 1)]
        mu = [(shown['P'][0][j] - off[j])*inv(A1) % P for j in (0, 1)]
        d1 = [(shown['K1'][0] - k['K1'][0] - shown['K0'][0]*mu[0] - shown['K0'][1]*mu[1]) % P,
              (shown['K1'][1] - k['K1'][1]) % P]
        t = [(q - bi)*inv(h) % P for q, bi in zip(Q, b)]
        S = (d1[0]*mpk2['A'][0] + d1[1]*mpk2['A'][1]
             - sum(y_i*(d0[0]*WA[0] + d0[1]*WA[1]) for y_i, WA in zip(y, mpk2['WA']))) % P
        assert S == shown['S'], b
    print(f"  all {len(members)} members (not only the subtree) have exactly one opening (d0, mu, d1, t)"
          f" consistent with K0', P, K1', Q_i and S;\n  the map randomness -> (K0', P, Q, K1') is triangular"
          f" and bijective, S is fixed by (V2): blinded key carries no id information")

# ---------------- all: known scalars ----------------

def fixed_world(senders, xs, *, no_d0=False, mask2=True, q_unmasked=False, l=2):
    """Everything but the broadcasts' fresh randomness is fixed, i.e. known to the adversary:
    msk incl. A and U, every member's key, rho, log H, the arbitrator's key and signing randomness.
    One world sends len(senders) broadcasts, broadcast k by senders[k] with vector xs[k]."""
    const = random.Random(42)
    msk, mpk = setup(const, l + 1)
    members = [[(m >> (l - 1 - i)) & 1 for i in range(l)] for m in range(2**l)]
    keys = {tuple(b): keygen(const, msk, b + [1]) for b in members}
    ask = [const.randrange(1, P) for _ in range(2*(l + 1) + 5)]
    cert = cert_sign(const, ask, flat(mpk))
    rho = const.randrange(1, P)
    mpk2 = scale(mpk, rho)
    def world(rng):
        g1, g2 = {'g1': 1}, {'g2': 1}
        for k, (b, x) in enumerate(zip(senders, xs)):
            cert2 = cert_adapt(rng, cert, rho)          # fresh psi
            ct, _, _ = encrypt(rng, mpk2, x)            # fresh s
            shown, _ = blind(rng, mpk2, keys[tuple(b)], b, no_d0=no_d0, mask2=mask2)
            Q = [(bit + (0 if q_unmasked else rng.randrange(P))*7) % P for bit in b]   # log H = 7, known
            g1 |= named(f'b{k}.1', [shown['K0'], shown['K1'], Q, cert2['Y1']])
            g2 |= named(f'b{k}.2', [ct['C0'], ct['C'], Y_of(mpk2, shown), shown['S'], cert2['Z']])
        return g1, g2, {}
    return world

def part_all() -> None:
    print("--- all: adversary knows msk, A, U, rho, every key, log H, arbitrator key (l = 2) ---")
    a, b = [0, 0], [0, 1]
    x = subtree_vector(a, [True, False])
    report("which of two members sent it", fixed_world([a], [x]), fixed_world([b], [x]), True)
    report("control: K0 not blinded (d0 = 0)",
           fixed_world([a], [x], no_d0=True), fixed_world([b], [x], no_d0=True), False)
    report("control: second component of P unmasked",
           fixed_world([a], [x], mask2=False), fixed_world([b], [x], mask2=False), False)
    report("control: Q_i without t_i",
           fixed_world([a], [x], q_unmasked=True), fixed_world([b], [x], q_unmasked=True), False)
    report("two broadcasts: same sender twice vs two different senders",
           fixed_world([a, a], [x, x]), fixed_world([a, b], [x, x]), True)

# ---------------- issuer ----------------

def issuer_world(issuers_of_broadcasts, l=2, held=()):
    """Two honest certified issuers (public keys and certificates published). The arbitrator's key
    and its signing randomness for the two certificates are fixed (known). No issuer secrets known."""
    const = random.Random(43)
    ask = [const.randrange(1, P) for _ in range(2*(l + 1) + 5)]
    ys = [const.randrange(1, P) for _ in range(2)]
    a = [0]*l
    x = subtree_vector(a, [True] + [False]*(l - 1))
    def world(rng):
        issuers = [setup(rng, l + 1) for _ in range(2)]
        certs = [dict(Z=y*sum(s*m for s, m in zip(ask, flat(mpk))) % P, Y1=inv(y), Y2=inv(y))
                 for y, (_, mpk) in zip(ys, issuers)]
        g1, g2 = {'g1': 1}, {'g2': 1} | named('mpk', [flat(m) for _, m in issuers])
        for i, bits in held:
            k = keygen(rng, issuers[i][0], bits + [1])
            g1 |= named(f'held{i}', [k['K0'], k['K1']])
        H = rng.randrange(1, P)
        g1['H'] = H
        for k, which in enumerate(issuers_of_broadcasts):
            msk, mpk = issuers[which]
            key = keygen(rng, msk, a + [1])
            rho = rng.randrange(1, P)
            mpk2 = scale(mpk, rho)
            cert2 = cert_adapt(rng, certs[which], rho)
            ct, _, _ = encrypt(rng, mpk2, x)
            shown, _ = blind(rng, mpk2, key, a)
            Q = [(bit + rng.randrange(P)*H) % P for bit in a]
            g1 |= named(f'b{k}.1', [shown['K0'], shown['K1'], Q, cert2['Y1']])
            g2 |= named(f'b{k}.2', [flat(mpk2), ct['C0'], ct['C'], Y_of(mpk2, shown), shown['S'], cert2['Z']])
        return g1, g2, {}
    return world

def part_issuer() -> None:
    print("--- issuer: arbitrator's signing key and signing randomness known, no member key (l = 2) ---")
    report("which issuer", issuer_world([0]), issuer_world([1]), True)
    report("control: holding a key from issuer 0", issuer_world([0], held=[(0, [1, 1])]),
           issuer_world([1], held=[(0, [1, 1])]), False)
    report("link two broadcasts: same issuer vs different issuers", issuer_world([0, 0]), issuer_world([0, 1]), True)

# ---------------- recv ----------------

def recv_world(x, held, l=3, sender=None, point=True):
    sender = sender or [0]*l
    def world(rng):
        msk, mpk = setup(rng, l + 1)
        rho = rng.randrange(1, P)
        mpk2 = scale(mpk, rho)
        ct, K, _ = encrypt(rng, mpk2, x)
        key = keygen(rng, msk, sender + [1])
        shown, _ = blind(rng, mpk2, key, sender)
        H = rng.randrange(1, P)
        g1 = {'g1': 1, 'H': H} | named('shown1', [shown['K0'], shown['K1']])
        g1 |= named('Q', [(b + rng.randrange(P)*H) % P for b in sender])
        g1 |= named('held', [[k['K0'], k['K1']] for k in (keygen(rng, msk, y + [1]) for y in held)])
        g2 = {'g2': 1} | named('mpkx', flat(mpk2)) | named('ct', [ct['C0'], ct['C']])
        g2 |= named('shown2', [Y_of(mpk2, shown), shown['S']])
        return g1, g2, ({'K': K} if point else {})
    return world

def part_recv() -> None:
    print("--- recv: receivers inside the subtree, l = 3, sender 000, derived point given ---")
    d = lambda j: subtree_vector([0, 0, 0], [i < j for i in range(3)])
    report("depth 1 vs 2, one receiver 001 (in both)", recv_world(d(1), [[0, 0, 1]]), recv_world(d(2), [[0, 0, 1]]), True)
    report("depth 1 vs 2, receivers 000 and 001 together (both in both)",
           recv_world(d(1), [[0, 0, 0], [0, 0, 1]]), recv_world(d(2), [[0, 0, 0], [0, 0, 1]]), True)
    report("depth 0 vs 1 vs 2 pairwise: 0 vs 2, receivers 000, 001 together",
           recv_world(d(0), [[0, 0, 0], [0, 0, 1]]), recv_world(d(2), [[0, 0, 0], [0, 0, 1]]), True)
    report("depth 2 vs 3, receiver 000 = the sender's own key, plus 001 (only in depth 2)",
           recv_world(d(2), [[0, 0, 0], [0, 0, 1]]), recv_world(d(3), [[0, 0, 0], [0, 0, 1]]), False)
    report("depth 1 vs 2, receiver 010 alone (only in depth 1): sanity",
           recv_world(d(1), [[0, 1, 0]]), recv_world(d(2), [[0, 1, 0]]), False)
    report("depth 1 vs 2, receivers 000, 001 together, sender 001 (i.e. a colluder is the sender's sibling)",
           recv_world(d(1), [[0, 0, 0], [0, 0, 1]], sender=[0, 0, 1]),
           recv_world(d(2), [[0, 0, 0], [0, 0, 1]], sender=[0, 0, 1]), True)

PARTS = dict(open=part_open, all=part_all, issuer=part_issuer, recv=part_recv)

if __name__ == "__main__":
    for p in (sys.argv[1:] or list(PARTS)):
        PARTS[p]()
