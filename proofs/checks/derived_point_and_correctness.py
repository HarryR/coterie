#!/usr/bin/python3
# Three points the paper keeps apart: the derived point K can be checked by anyone holding mpk
# (paper/README.md#derived-point-test), correctness is exact, with its two zero cases
# (#correctness), and what the receiver's filter is and is not relied on for (#receive).
# Run from the repository root:  make checks
import itertools
from dataclasses import replace
from sympy import expand
from coterie.construction import scheme
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve, secret
from coterie.hazmat.params import params
from coterie.construction.policy import encode
from coterie.hazmat.hashes import h_rho
from coterie.hazmat.zipe import MPK, MSK, _mat_T_vec, _mat_vec, add, e, inner, lift, scale

l = 2
pp = params(SymbolicCurve(), l)
cv = pp.curve
members = list(itertools.product([0, 1], repeat=l))

# ---- [1] a candidate for the derived point K can be checked by anyone holding mpk ----
# The wire carries A_1' = [H_rho(K)]A_1. So K is not indistinguishable from random given the
# broadcast (#target-and-key-secrecy claims secrecy of the exported key, not of K); what can be claimed is that K cannot be computed.
ask, apk = scheme.arb_setup(pp)
mpk, msk = scheme.issuer_setup(pp); sigma = scheme.certify(pp, ask, mpk)
keys = {b: scheme.issue(pp, msk, b) for b in members}
me = members[0]
z = secret('z')
beta, _ = scheme.broadcast_vector(pp, mpk, sigma, keys[me], encode(me, l), z=z)
K = zipe.derived_point(pp, mpk, z)
A1_wire = beta.mpk.A[0]
assert mpk.A[0]*h_rho(pp, K) == A1_wire
assert mpk.A[0]*h_rho(pp, zipe.derived_point(pp, mpk, secret('z'))) != A1_wire     # an unrelated point of the same form
assert mpk.A[0]*h_rho(pp, K*cv.pairing(cv.G1, cv.G2)) != A1_wire                    # the real one, shifted
print("[1] a candidate K is checkable against the wire: [H_rho(K)]A_1 == A_1' holds for the real K only")

# ---- [3] exact correctness, and the two zero cases the symbolic model cannot see ----
# Setup written out so that a, u, v are in hand (zipe.setup keeps them local).
def setup(n, v=None):
    a = (secret('a'), secret('a'))
    k = (secret('k'), secret('k'))
    u = ((secret('u'), secret('u')), (secret('u'), secret('u')))
    if v is None:
        v = (secret('v'), secret('v'))
    om = tuple(((secret('w'), secret('w')), (secret('w'), secret('w'))) for _ in range(n))
    pk = MPK(A=lift(cv.G2, a), U=lift(cv.G2, _mat_T_vec(u, a)), W=tuple(lift(cv.G2, _mat_T_vec(o, a)) for o in om),
             T=cv.G2*inner(k, a))
    return pk, MSK(k=k, v=v, omega=om), a, u, v

n = l + 1
gt = cv.pairing(cv.G1, cv.G2)
mpk3, msk3, a, u, v = setup(n)
auv = expand(inner(a, _mat_vec(u, v)))
x = [secret('x') for _ in range(n)]
y = [secret('y') for _ in range(n)]
r, s = secret('r'), secret('s')
sk = zipe.keygen(pp, msk3, y, r=r)
ct, K3 = zipe.enc(pp, mpk3, x, s=s)
assert zipe.dec(pp, sk, ct) == K3 * gt**(-s*r*inner(x, y)*auv)
print("[3] Dec = K * e(G1,G2)^(-s r <x,y> a^T u v), for symbolic x, y, r, s")

# r = 0: the key passes (KeyEq) and decrypts every target. K0 is the identity, K1 = [k]G1.
sk0 = zipe.keygen(pp, msk3, y, r=0)
assert e(pp, sk0.K1, mpk3.A) == cv.pairing(cv.G1, mpk3.T) * e(pp, sk0.K0, scale(mpk3.A, 0))
assert zipe.dec(pp, sk0, ct) == K3 and all(P.is_identity() for P in sk0.K0)
print("    r = 0: the key decrypts a ciphertext for any x")

# a^T u v = 0 with every public key component non-identity: every key decrypts every target.
mpk4, msk4, a4, u4, v4 = setup(n)
ua = _mat_T_vec(u4, a4)
c = secret('c')
v_bad = (ua[1]*c, -ua[0]*c)                                             # orthogonal to u^T a
msk4 = replace(msk4, v=v_bad)
assert expand(inner(a4, _mat_vec(u4, v_bad))) == 0
assert not any(P.is_identity() for P in mpk4.vector())
sk4 = zipe.keygen(pp, msk4, y, r=r)
ct4, K4 = zipe.enc(pp, mpk4, x, s=s)
assert zipe.dec(pp, sk4, ct4) == K4
print("    a^T u v = 0: no identity in mpk, and every key decrypts a ciphertext for any x")

# The member-side test in KeyVerify: e(K0, U) = e(G1,G2)^(r a^T u v), so it is the identity
# exactly in these two cases.
assert e(pp, sk.K0, mpk3.U) == gt**(r*auv)
assert e(pp, sk0.K0, mpk3.U).is_identity() and e(pp, sk4.K0, mpk4.U).is_identity()
assert zipe.key_verify(pp, mpk3, zipe.keygen(pp, msk3, [0, 1, 1]))
assert not zipe.key_verify(pp, mpk3, zipe.keygen(pp, msk3, [0, 1, 1], r=0))
assert not zipe.key_verify(pp, mpk4, zipe.keygen(pp, msk4, [0, 1, 1]))
print("    e(K0, U) = e(G1,G2)^(r a^T u v): KeyVerify rejects both")

# ---- [5] the member's guarantee comes from Check, not from the "is this for me" test ----
# There is no AEAD any more. Receive drops a broadcast as not-for-me when [H_rho(K^)]A_1 is not
# the A_1' on the wire, and that test is only a filter. Skip it altogether, the worst a sender
# or a hub could achieve by defeating it: Check against the member's own [H_rho(K^)]mpk still
# accepts exactly the right members.
def check_without_filter(m, beta):
    K_hat = zipe.dec(pp, keys[m], beta.ct)
    return scheme.check_failure(pp, mpk.scaled(h_rho(pp, K_hat)), beta)

# an honest broadcast to a depth-1 subtree
beta, _ = scheme.broadcast(pp, mpk, sigma, keys[me], 1)
for m in members:
    inside = m[0] == me[0]
    assert (check_without_filter(m, beta) is None) == inside, m
    assert (scheme.receive_failure(pp, mpk, keys[m], beta) is None) == inside, m

# the colluding arbitrator of #local-verification (doctored key, claimed target everyone)
delta = [1, -1] + [0]*(l - 1)
doctored = replace(mpk, W=tuple(add(W_i, scale(mpk.U, d_i)) for W_i, d_i in zip(mpk.W, delta)))
beta, _ = scheme.broadcast(pp, doctored, scheme.certify(pp, ask, doctored), keys[me], 0)
assert scheme.arb_check(pp, apk, beta)
verdicts = {m: check_without_filter(m, beta) for m in members}
assert all(verdict is not None for verdict in verdicts.values()), verdicts
print("[5] with the not-for-me filter skipped: an honest broadcast is accepted by exactly the subtree,")
print("    and the doctored-key broadcast by nobody:", sorted(set(verdicts.values())))
