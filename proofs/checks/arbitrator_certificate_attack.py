#!/usr/bin/python3
# What a receiver may conclude from the ARBITRATOR'S certificate if the arbitrator is not
# trusted: nothing about their own issuer. An arbitrator colluding with one member signs a
# doctored public key  W_i'' = W_i + a_i*U  with <a, y_colluder> = 0. The colluder's real key
# still verifies against it, every statement holds for a subtree on the colluder's own path,
# and the ciphertext is in truth one for  x'' + a  under the real public key.
# The paper's account: "The certificate is the arbitrator's, not the members'"
# (paper/README.md#local-verification).
# Run from the repository root:  make checks
import itertools
from dataclasses import replace
from coterie.construction import scheme
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import params
from coterie.construction.policy import encode
from coterie.hazmat.zipe import add, scale

l = 2
pp = params(SymbolicCurve(), l)
ask, apk = scheme.arb_setup(pp)
mpk, msk = scheme.issuer_setup(pp)
members = list(itertools.product([0, 1], repeat=l))
keys = {b: scheme.issue(pp, msk, b) for b in members}

colluder = (0, 0)
a = [1, -1, 0]                                           # <a, (0,0,1)> = 0
doctored = replace(mpk, W=tuple(add(W_i, scale(mpk.U, a_i)) for W_i, a_i in zip(mpk.W, a)))
sigma = scheme.certify(pp, ask, doctored)                # the arbitrator's own signature

z = pp.curve.random_scalar('z')
beta, _ = scheme.broadcast_vector(pp, doctored, sigma, keys[colluder], encode(colluder, 0), z=z)   # "depth 0, the whole group"
K = zipe.derived_point(pp, doctored, z)
verdict = scheme.arb_check_failure(pp, apk, beta)
print("arbitrator-style check (V1)-(V3):", "ok" if verdict is None else verdict)
assert verdict is None
readers = [m for m in members if zipe.dec(pp, keys[m], beta.ct) == K]
print("claimed target: everyone. Members whose REAL keys decrypt:", readers)
assert readers == [(0, 0), (1, 1)]
