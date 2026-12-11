#!/usr/bin/python3
# Statements (a)-(e) of "Checking a broadcast" (paper/README.md#broadcast-verification), attacked
# through coterie/construction/scheme.py and proof.py.
#   [1] s = 0 satisfies every statement and is stopped only by (V0)
#   [2] a separate s per OR branch admits reader sets that are not a subtree: why every branch
#       restates the anchor [s]A_1' = C_{0,1}
# Run from the repository root:  make checks
import itertools
from dataclasses import replace
from coterie.construction import scheme
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve, secret
from coterie.hazmat.params import params
from coterie.construction.policy import encode, encode_pinned
from coterie.construction.proof import blocks_of, prove, rel_b, rel_d, subtree_relations, verify
from coterie.hazmat.zipe import Ciphertext, add, scale, sub


def setup(l):
    pp = params(SymbolicCurve(), l)
    ask, apk = scheme.arb_setup(pp)
    mpk, msk = scheme.issuer_setup(pp)
    sigma = scheme.certify(pp, ask, mpk)
    members = list(itertools.product([0, 1], repeat=l))
    keys = {b: scheme.issue(pp, msk, b) for b in members}
    return pp, apk, mpk, sigma, members, keys


def is_path_subtree(sender, readers, members, l):
    return any(set(readers) == {m for m in members if m[:j] == sender[:j]} for j in range(l + 1))


# ---- 1. s = 0: C0 is the identity, every C_i is the identity, K = 1 -------------------------
def s_zero(l=3):
    pp, apk, mpk, sigma, members, keys = setup(l)
    me = members[0]
    x = encode(me, l)
    draft = scheme.prepare(pp, mpk, sigma, keys[me], x)
    stmt0, w0 = replace(draft.stmt, ct=zipe.ciphertext(draft.mpk, x, 0)), replace(draft.witness, s=0)
    beta = replace(draft, stmt=stmt0).broadcast(prove(pp, stmt0, w0, strict=False))
    derived = zipe.derived_point(pp, beta.mpk, 0)
    verdict = scheme.arb_check_failure(pp, apk, beta)
    readers = [m for m in members if zipe.dec(pp, keys[m], beta.ct) == derived]
    _, msk_z = scheme.issuer_setup(pp)
    outsider = zipe.dec(pp, scheme.issue(pp, msk_z, me), beta.ct) == derived
    print(f"[1] s=0, claimed depth {l}: arbitrator={verdict!r}; K is GT identity: {derived.is_identity()}; "
          f"members decrypting {len(readers)}/{len(members)}; key of an UNRELATED issuer decrypts: {outsider}")
    # Found with the arbitrator answering "ok". Since fixed: the statements still all hold at
    # s = 0, and the verifier now rejects an identity C_0 before them, at (V0).
    assert subtree_relations(pp, stmt0, w0) and verify(pp, stmt0, beta.pi) and len(readers) == len(members) and outsider
    assert verdict == "V0"


# ---- 2. (e) with a separate s per OR branch (what a CDS OR proof gives if a branch does not ----
# restate C0): exhaustive over branch choices and s-labels, C_n solved from (d) --------------
def relaxed_s(l):
    pp, apk, mpk, sigma, members, keys = setup(l)
    blocks = blocks_of([l])
    n_cases, n_bad = 0, 0
    for sender in members:
        draft = scheme.prepare(pp, mpk, sigma, keys[sender], encode_pinned(sender, (True,) * l))
        mpk2 = draft.mpk
        w = draft.witness
        s = w.s
        derived = zipe.derived_point(pp, mpk2, s)
        alt = [secret('sx') for _ in range(l)]
        # per coordinate: kind in {pin, dc}; label 0 = the s of (a), k>0 = alt[k-1]
        for kinds in itertools.product(['pin', 'dc'], repeat=l):
            # dc at i forces dc at i+1 (pinned branches cannot produce a pure W term)
            if any(kinds[i] == 'dc' and kinds[i + 1] != 'dc' for i in range(l - 1)):
                continue
            for labels in itertools.product(range(l + 1), repeat=l):
                # a dc branch at i uses one s for C_i and C_{i+1}
                if any(kinds[i] == 'dc' and labels[i] != labels[i + 1] for i in range(l - 1)):
                    continue
                sv = [s if k == 0 else alt[k - 1] for k in labels]
                C = []
                for i in range(l):
                    if kinds[i] == 'dc':
                        C.append(scale(mpk2.W[i], sv[i]))
                    elif sender[i] == 0:
                        C.append(scale(add(mpk2.W[i], mpk2.U), sv[i]))
                    else:
                        C.append(scale(sub(mpk2.W[i], mpk2.U), sv[i]))
                # (d): sum b_i C_i + C_n = s (W_n' + sum b_i W_i')
                Cn = scale(mpk2.W[l], s)
                for i in range(l):
                    if sender[i]:
                        Cn = add(Cn, sub(scale(mpk2.W[i], s), C[i]))
                ct = Ciphertext(C0=scale(mpk2.A, s), C=(*C, Cn))
                stmt = replace(draft.stmt, ct=ct)
                assert rel_b(pp, stmt, w, blocks) and rel_d(pp, stmt, w, blocks)
                readers = [m for m in members if zipe.dec(pp, keys[m], ct) == derived]
                n_cases += 1
                if not is_path_subtree(sender, readers, members, l):
                    n_bad += 1
                    print("   non-subtree:", sender, kinds, labels, readers)
    print(f"[2] l={l}: per-branch s, {n_cases} broadcasts satisfying (b),(d) and a per-branch (e): "
          f"{n_bad} with a reader set that is not a subtree on the sender's path")


if __name__ == "__main__":
    s_zero(2)
    s_zero(3)
    relaxed_s(2)
    relaxed_s(3)
