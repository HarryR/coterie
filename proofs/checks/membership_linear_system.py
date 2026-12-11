#!/usr/bin/python3
# Restriction soundness, step 5, "Membership" (paper/README.md#restriction-soundness): a generic
# linear-algebra check. Run from the repository root:  make checks
#
# Question: can an adversary pass (V2) with (b) and (c) of "Checking a broadcast" while committing to a vector
# y = (b, 1) for which it holds no key?
#
# Model. Everything secret is a formal variable (zipe_setup / zipe_keygen symbols). The adversary
# outputs K0', K1' as linear combinations, with unknown coefficients, of every G1 element it has:
# g1, H, the components of its keys, and optionally the blinded key of someone else's honest
# broadcast. S is a linear combination, with unknown known-to-the-adversary coefficients, of the
# G2 bases allowed by (c): A_1', A_2', all components of all W_i' (optionally also U', tau').
# P is fixed by (b) to sum b_i W_i' + (mu_1 A_1', mu_2 A_1'). The term e(K0', mask) equals
# e(mu_1 K0'_1 + mu_2 K0'_2, A_1'); it is relaxed to e(Z, A_1') with Z a FREE combination of the
# G1 elements, which only gives the adversary more room and keeps the system linear.
# (V2) must then hold as a polynomial identity in the secrets: collect coefficients of every
# monomial, get a linear system in the adversary's coefficients, and test consistency.
import itertools
from sympy import Symbol, Poly, expand, linear_eq_to_matrix, Matrix
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve, secret
from coterie.hazmat.params import params
from coterie.construction.policy import key_vector

pp = params(SymbolicCurve(), 2)

def unknowns(prefix, n):
    return [Symbol(f'z_{prefix}{i}') for i in range(n)]

def solvable(l, held, commit, shared_r=False, other_broadcast=None, extra_G2=lambda mpk: [], mu_c=None):
    """held: list of id bit tuples the adversary has keys for. commit: the y-prefix (b) it commits to.
    Returns True iff (V2) can hold identically."""
    n = l + 1
    mpk0, msk = zipe.setup(pp, n)
    mpk = mpk0.scaled(7)                    # rho known to the adversary; any constant does
    r_shared = secret('r')
    g1elems = [1, pp.H.value]
    for bits in held:
        k = zipe.keygen(pp, msk, key_vector(bits), r=r_shared if shared_r else None)
        g1elems += [e.value for e in k.K0 + k.K1]
    if other_broadcast is not None:
        # an honest member's blinded key from a public broadcast: K0+d0, K1+d1+(mu.K0', 0)
        k = zipe.keygen(pp, msk, key_vector(other_broadcast))
        d0 = [secret('dd'), secret('dd')]; d1 = [secret('dd'), secret('dd')]; mm = [secret('mm'), secret('mm')]
        K0b = [k.K0[0].value + d0[0], k.K0[1].value + d0[1]]
        K1b = [k.K1[0].value + d1[0] + mm[0]*K0b[0] + mm[1]*K0b[1], k.K1[1].value + d1[1]]
        g1elems += K0b + K1b
    E = len(g1elems)
    u0, u1, v0, v1, zz = (unknowns(p, E) for p in ('a', 'b', 'c', 'd', 'Z'))
    lin = lambda coefs: sum(c*e for c, e in zip(coefs, g1elems))
    K0p = [lin(u0), lin(u1)]
    K1p = [lin(v0), lin(v1)]
    Z = lin(zz)
    A = [e.value for e in mpk.A]
    WA = [[e.value for e in W_i] for W_i in mpk.W]
    tau = mpk.T.value
    bases = A + [c for WA_i in WA for c in WA_i] + [e.value for e in extra_G2(mpk)]
    w = unknowns('S', len(bases))
    S = sum(c*b for c, b in zip(w, bases))
    y = list(commit) + [1]
    Wy = [sum(y_i*WA_i[c] for y_i, WA_i in zip(y, WA)) for c in range(2)]
    # (V2): K1'.A' = tau' + S + K0'.(W_n' + sum b_i W_i') + (mask term)
    expr = K1p[0]*A[0] + K1p[1]*A[1] - tau - S - K0p[0]*Wy[0] - K0p[1]*Wy[1]
    expr -= (Z*A[0] if mu_c is None else (mu_c[0]*K0p[0] + mu_c[1]*K0p[1])*A[0])
    unk = u0 + u1 + v0 + v1 + zz + w
    secrets = sorted(expand(expr).free_symbols - set(unk), key=str)
    eqs = Poly(expand(expr), *secrets).coeffs()
    M, rhs = linear_eq_to_matrix(eqs, unk)
    aug = M.row_join(rhs)
    return M.rank() == aug.rank()

def main():
    l = 2
    ids = list(itertools.product([0, 1], repeat=l))
    print("l = 2. 'True' means (V2)+(b)+(c) is satisfiable as an identity.")
    # sanity: holding the key for the committed vector works
    for b in ids:
        assert solvable(l, [b], b)
    print("  hold y, commit y                                  : True for all 4 ids (sanity)")
    # 1. no key
    res = [solvable(l, [], b) for b in ids]
    print("  no key, commit any id                             :", res); assert not any(res)
    # sanity: if tau' were an allowed base of S, no key is needed (forged_S_test)
    r = solvable_with_tau(l)
    print("  no key, tau' allowed in S (sanity)                :", r); assert r
    # 2. one key, commit another id
    res = {(h, b): solvable(l, [h], b) for h in ids for b in ids if b != h}
    print("  one key, commit a different id (12 pairs)         :", any(res.values())); assert not any(res.values())
    # 3. three keys, commit the fourth; also non-bit affine combinations of held vectors
    for b in ids:
        held = [h for h in ids if h != b]
        r = solvable(l, held, b)
        print(f"  keys {held}, commit {b}       :", r); assert not r
    held = [(0, 0), (0, 1), (1, 0)]
    for c in [(1, 1), (2, 0), (-1, 1)]:
        r = solvable(l, held, c)
        print(f"  keys {held}, commit non-held y-prefix {c}:", r); assert not r
    # 3b. U' added to the bases of S does not help
    r = solvable_with_U(l, [(0, 0), (0, 1), (1, 0)], (1, 1))
    print("  3 keys, U' also allowed in S, commit (1,1)        :", r); assert not r
    # 3c. plus the blinded key from an honest broadcast by the victim (1,1)
    r = solvable(l, [(0, 0), (0, 1), (1, 0)], (1, 1), other_broadcast=(1, 1))
    print("  3 keys + victim's public blinded key, commit (1,1):", r); assert not r
    # 3d. exact mask term (mu fixed) rather than the relaxation, for one mu
    r = solvable(l, [(0, 0), (0, 1), (1, 0)], (1, 1), mu_c=(3, 5))
    print("  3 keys, exact mask with mu=(3,5), commit (1,1)    :", r); assert not r
    # 4. NOT the issuer's behaviour, a control: three keys sharing one r give every affine combination
    r = solvable(l, [(0, 0), (0, 1), (1, 0)], (1, 1), shared_r=True)
    print("  CONTROL: 3 keys with the SAME r, commit (1,1)     :", r); assert r

def solvable_with_tau(l):
    return solvable(l, [], (0, 0), extra_G2=lambda mpk: [mpk.T])

def solvable_with_U(l, held, commit):
    return solvable(l, held, commit, extra_G2=lambda mpk: list(mpk.U))

if __name__ == "__main__":
    main()
