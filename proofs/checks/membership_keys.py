#!/usr/bin/python3
# Restriction soundness, step 5 (paper/README.md#restriction-soundness): concrete checks in the
# symbolic model. Run from the repository root:  make checks
#  1. CONTROL (not the issuer's behaviour): if the issuer ever reuses r across keys, three keys
#     give a full key for a fourth id by an affine combination, and the whole arbitrator check
#     (V1, V2, (a)-(e)) accepts a broadcast committed to an id nobody was issued.
#  2. A structured replacement for (c): S on the four bases A_1', A_2', (W_n'+P)_1, (W_n'+P)_2.
#     The honest S has that form, and the extracted coefficients turn the blinded key into a
#     (KeyEq) key for exactly the committed y.
#  3. (KeyEq) implies decryption: any (K0, K1) passing (KeyEq) for y decrypts every x with <x,y>=0.
from coterie.construction import scheme
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve, secret
from coterie.hazmat.params import params
from coterie.construction.policy import encode, key_vector
from coterie.construction.proof import committed
from coterie.hazmat.zipe import SK, add, dot, lift

pp = params(SymbolicCurve(), 2)
cv = pp.curve

def shared_r_attack():
    ask, apk = scheme.arb_setup(pp)
    mpk, msk = scheme.issuer_setup(pp); sigma = scheme.certify(pp, ask, mpk)
    r = secret('r')
    ka, kb, kc = (zipe.keygen(pp, msk, key_vector(b), r=r) for b in [(0, 0), (0, 1), (1, 0)])
    target = (1, 1)            # (0,1,1) + (1,0,1) - (0,0,1) = (1,1,1)
    forged = SK(y=key_vector(target), K0=ka.K0, K1=tuple(b + c - a for a, b, c in zip(ka.K1, kb.K1, kc.K1)))
    assert zipe.key_verify(pp, mpk, forged)
    beta, _ = scheme.broadcast_vector(pp, mpk, sigma, forged, encode(target, 2))
    verdict = scheme.arb_check_failure(pp, apk, beta)
    print("CONTROL, shared r: broadcast pinned to (1,1) from keys (0,0),(0,1),(1,0):", "ok" if verdict is None else verdict)
    assert verdict is None
    # with fresh r the same combination fails (KeyEq)
    ka, kb, kc = (zipe.keygen(pp, msk, key_vector(b)) for b in [(0, 0), (0, 1), (1, 0)])
    forged = SK(y=key_vector(target), K0=ka.K0, K1=tuple(b + c - a for a, b, c in zip(ka.K1, kb.K1, kc.K1)))
    fresh = zipe.key_verify(pp, mpk, forged)
    print("fresh r, same combination passes KeyEq:", fresh)
    assert not fresh

def structured_c():
    pp3 = params(cv, 3)
    l = 3
    ask, _ = scheme.arb_setup(pp3)
    mpk0, msk = scheme.issuer_setup(pp3)
    bits = (1, 0, 1)
    key = scheme.issue(pp3, msk, bits)
    draft = scheme.prepare(pp3, mpk0, scheme.certify(pp3, ask, mpk0), key, encode(bits, l))
    beta = draft.stmt                               # the blinded key and S are fields of the statement
    mpk = draft.mpk                                 # [rho]mpk0
    stmt, w = draft.stmt, draft.witness
    Y = committed(stmt)                             # W_n' + P
    mu, f, g = w.mu[0], w.f, w.g
    assert beta.S == dot(f, mpk.A) + dot(g, Y)
    print("honest S = f.A' + g.(W_n'+P) with f = (d1_1 + d0.mu, d1_2), g = -d0: True")
    # from ANY (K0', K1', S = f.A' + g.(W_n'+P)) passing (V2): K0 = K0' + g, K1 = K1' - f - (mu.K0, 0)
    def shifted(K0p, K1p):
        K0 = add(K0p, lift(cv.G1, g))
        K1 = add(K1p, lift(cv.G1, (-f[0], -f[1])))
        return K0, (K1[0] - (K0[0]*mu[0] + K0[1]*mu[1]), K1[1])
    K0, K1 = shifted(beta.K0, beta.K1)
    assert zipe.key_verify(pp3, mpk, SK(y=key_vector(bits), K0=K0, K1=K1))
    print("extracted (K0, K1) passes KeyEq for the committed y: True")
    # the algebra behind the shift, for arbitrary K0', K1' in G1 (formal): V2 <=> KeyEq(shifted)
    K0p = lift(cv.G1, (secret('u'), secret('u'))); K1p = lift(cv.G1, (secret('v'), secret('v')))
    e = cv.pairing
    v2 = e(K1p[0], mpk.A[0]) * e(K1p[1], mpk.A[1]) / (
         e(cv.G1, mpk.T + dot(f, mpk.A) + dot(g, Y)) * e(K0p[0], Y[0]) * e(K0p[1], Y[1]))
    K0, K1 = shifted(K0p, K1p)
    Wy = [mpk.W[-1][c] + sum((mpk.W[i][c]*bits[i] for i in range(l)), mpk.A[0]*0) for c in range(2)]
    keq = e(K1[0], mpk.A[0]) * e(K1[1], mpk.A[1]) / (
          e(cv.G1, mpk.T) * e(K0[0], Wy[0]) * e(K0[1], Wy[1]))
    assert v2 == keq
    print("for formal K0', K1': V2 residual == KeyEq residual of the shifted key: True")

def keyeq_decrypts():
    mpk, msk = scheme.issuer_setup(pp)
    # a formal (K0, K1) forced to satisfy KeyEq: K1_2 is free, K1_1 solved from the equation
    y = (1, 1, 1)
    k0 = (secret('u'), secret('u')); k12 = secret('v')
    A = [e.value for e in mpk.A]; Wy = [sum(y_i*W_i[c].value for y_i, W_i in zip(y, mpk.W)) for c in range(2)]
    k11 = (mpk.T.value + k0[0]*Wy[0] + k0[1]*Wy[1] - k12*A[1]) / A[0]
    sk = SK(y=y, K0=lift(cv.G1, k0), K1=lift(cv.G1, (k11, k12)))
    assert zipe.key_verify(pp, mpk, sk)
    x = [1, -2, 1]                                  # <x, y> = 0
    ct, K = zipe.enc(pp, mpk, x)
    decrypts = zipe.dec(pp, sk, ct) == K
    print("any KeyEq-passing (K0, K1) for y decrypts x with <x,y> = 0:", decrypts)
    assert decrypts

if __name__ == "__main__":
    shared_r_attack()
    structured_c()
    keyeq_decrypts()
