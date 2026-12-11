#!/usr/bin/python3
# An independent instantiation of the paper's appendix (paper/README.md#subtree-transcript), "Subtree proof
# transcript" (the Fiat-Shamir proof for relations (a)-(e)), written from the appendix's text
# and run against real broadcasts made by the package.
#
# What is checked, on the symbolic curve for every leaf and depth at 1, 2 and 3 id bits, and on
# BN254 for one case:
#   completeness      an honest proof verifies
#   size and cost     9l + 8 field elements; 3l commitments in G1 and 11l + 5 in G2
#   binding           a proof does not verify against another public key, another ciphertext,
#                     another tag, or after any single response or challenge is changed
#   hash layout       the package's challenge is the framed hash of the label, the statement
#                     points, the tag and the first messages, in that order
#   simulation        with the proof hash programmed, a proof verifies with no witness
#   extraction        two transcripts with the same first messages and different root
#                     challenges give back the witness, per branch as the appendix says
# The fork argument and the simulation bound are arguments, not computations.
# Run from the repository root:  make checks
import itertools
from dataclasses import dataclass, replace
from typing import Any, Callable, Sequence
from coterie.construction import proof as package_proof, scheme
from coterie.construction.policy import encode
from coterie.construction.proof import Statement, Witness
from coterie.hazmat.curve import Curve, Scalar
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import Params, params

Point = Any

@dataclass
class Eq:
    """target = sum over (i, base) of [w_i]base"""
    target: Point
    terms: list[tuple[int, Point]]

def evaluate(eq: Eq, w: Sequence[Scalar]) -> Point:
    total = None
    for i, base in eq.terms:
        term = base*w[i]
        total = term if total is None else total + term
    return total

def real_commitments(eqs: Sequence[Eq], k: Sequence[Scalar]) -> list[Point]:
    return [evaluate(eq, k) for eq in eqs]

def reconstructed(eqs: Sequence[Eq], z: Sequence[Scalar], d: Scalar) -> list[Point]:
    """F(z) - [d]Y"""
    return [evaluate(eq, z) - eq.target*d for eq in eqs]

# ---- the maps, from the appendix ----

def common_map(pp: Params, st: Statement) -> list[Eq]:
    """(a)-(d). Witness order: s, mu_1, mu_2, b_1..b_l, t_1..t_l, f_1, f_2, g_1, g_2."""
    l, pk, ct, G1, H = pp.l, st.pk, st.ct, pp.curve.G1, pp.H
    S_, MU, B, T, F, G = 0, 1, 3, 3 + l, 3 + 2*l, 5 + 2*l
    P = st.P[0]
    Y = (pk.W[l][0] + P[0], pk.W[l][1] + P[1])                      # W_n' + P
    eqs: list[Eq] = []
    for j in range(2):                                              # (a) C_0 = [s]A'
        eqs.append(Eq(ct.C0[j], [(S_, pk.A[j])]))
    for j in range(2):                                              # (b) P = sum [b_i]W_i' + ([mu_1]A_1', [mu_2]A_1')
        eqs.append(Eq(P[j], [(B + i, pk.W[i][j]) for i in range(l)] + [(MU + j, pk.A[0])]))
    for i in range(l):                                              # (b) Q_i = [b_i]G1 + [t_i]H
        eqs.append(Eq(st.Q[i], [(B + i, G1), (T + i, H)]))
    eqs.append(Eq(st.S, [(F, pk.A[0]), (F + 1, pk.A[1]), (G, Y[0]), (G + 1, Y[1])]))     # (c)
    for j in range(2):                                              # (d), witnesses on the left, target C_n
        eqs.append(Eq(ct.C[l][j], [(S_, Y[j]), (MU + j, -ct.C0[0])] + [(B + i, -ct.C[i][j]) for i in range(l)]))
    return eqs

def branch_maps(pp: Params, st: Statement, i: int) -> list[list[Eq]]:
    """The three branches of (e) at bit i, each opening with the anchor [s_i]A_1' = C_01."""
    l, pk, ct, G1, H = pp.l, st.pk, st.ct, pp.curve.G1, pp.H
    anchor = Eq(ct.C0[0], [(0, pk.A[0])])
    pinned0 = [anchor] + [Eq(ct.C[i][j], [(0, pk.W[i][j] + pk.U[j])]) for j in range(2)] + [Eq(st.Q[i], [(1, H)])]
    pinned1 = [anchor] + [Eq(ct.C[i][j], [(0, pk.W[i][j] - pk.U[j])]) for j in range(2)] + [Eq(st.Q[i] - G1, [(1, H)])]
    free = [anchor] + [Eq(ct.C[i][j], [(0, pk.W[i][j])]) for j in range(2)]
    if i + 1 < l:
        free += [Eq(ct.C[i + 1][j], [(0, pk.W[i + 1][j])]) for j in range(2)]
    return [pinned0, pinned1, free]

BRANCH_WITNESSES = (2, 2, 1)            # (s_i, t_i'), (s_i, t_i'), (s_i)

def statement_elements(st: Statement) -> list[Point]:
    return [*st.pk.vector(), *st.ct.C0, *(c for C in st.ct.C for c in C), *st.K0, *st.K1,
            *(p for P in st.P for p in P), *st.Q, st.S]

# ---- the proof hash: an oracle the tests can program ----

class ProofHash:
    def __init__(self, curve: Curve) -> None:
        self.curve = curve
        self.table: dict[tuple[bytes, ...], Scalar] = {}
    def key(self, st: Statement, commitments: Sequence[Point]) -> tuple[bytes, ...]:
        # the paper's order: the statement points, the tag as one part, then the first messages
        return (b"proof", *(self.curve.encode(e) for e in statement_elements(st)), b"tag:" + st.tag,
                *(self.curve.encode(e) for e in commitments))
    def __call__(self, st: Statement, commitments: Sequence[Point]) -> Scalar:
        key = self.key(st, commitments)
        if key not in self.table:
            self.table[key] = self.curve.random_scalar('c')
        return self.table[key]
    def program(self, st: Statement, commitments: Sequence[Point], c: Scalar) -> None:
        key = self.key(st, commitments)
        assert key not in self.table, "programming conflict"
        self.table[key] = c

@dataclass
class FSProof:
    c: Scalar
    common: list[Scalar]
    bits: list[tuple[Scalar, Scalar, list[list[Scalar]]]]       # per bit: d_1, d_2, three response vectors

    def field_elements(self) -> int:
        return 1 + len(self.common) + sum(2 + sum(len(z) for z in zs) for _, _, zs in self.bits)

def holds(eqs: Sequence[Eq], w: Sequence[Scalar]) -> bool:
    return all(evaluate(eq, w) == eq.target for eq in eqs)

def prove(pp: Params, st: Statement, w: Witness, H: ProofHash, masks: Callable[[int], list[Scalar]] | None = None) -> FSProof:
    rnd = pp.curve.random_scalar
    fresh = masks or (lambda n: [rnd('k') for _ in range(n)])
    wc = [w.s, *w.mu[0], *w.b, *w.t, *w.f, *w.g]
    common = common_map(pp, st)
    assert holds(common, wc), "the witness does not satisfy (a)-(d)"
    kc = fresh(len(wc))
    commitments = real_commitments(common, kc)
    state = []
    for i in range(pp.l):
        maps = branch_maps(pp, st, i)
        local = [[w.s, w.t[i]], [w.s, w.t[i]], [w.s]]
        true = [j for j in range(3) if holds(maps[j], local[j])]
        assert len(true) == 1, f"bit {i}: {len(true)} branches hold"
        ds, zs, ks = [None]*3, [None]*3, None
        for j in range(3):
            if j == true[0]:
                ks = fresh(BRANCH_WITNESSES[j])
                commitments += real_commitments(maps[j], ks)
            else:
                ds[j] = rnd('d'); zs[j] = [rnd('z') for _ in range(BRANCH_WITNESSES[j])]
                commitments += reconstructed(maps[j], zs[j], ds[j])
        state.append((true[0], ds, zs, ks, local[true[0]]))
    c = H(st, commitments)
    bits = []
    for j_true, ds, zs, ks, wl in state:
        ds[j_true] = c - sum(d for j, d in enumerate(ds) if j != j_true)
        zs[j_true] = [k + ds[j_true]*x for k, x in zip(ks, wl)]
        bits.append((ds[0], ds[1], zs))
    return FSProof(c=c, common=[k + c*x for k, x in zip(kc, wc)], bits=bits)

def all_commitments(pp: Params, st: Statement, pi: FSProof) -> list[Point]:
    commitments = reconstructed(common_map(pp, st), pi.common, pi.c)
    for i, (d1, d2, zs) in enumerate(pi.bits):
        maps = branch_maps(pp, st, i)
        for j, d in enumerate((d1, d2, pi.c - d1 - d2)):
            commitments += reconstructed(maps[j], zs[j], d)
    return commitments

def verify(pp: Params, st: Statement, pi: FSProof, H: ProofHash) -> bool:
    if len(pi.bits) != pp.l or len(pi.common) != 2*pp.l + 7:
        return False
    return pp.curve.is_zero(H(st, all_commitments(pp, st, pi)) - pi.c)

def simulate(pp: Params, st: Statement, H: ProofHash) -> FSProof:
    """No witness: choose the root challenge, two challenges per bit and every response, rebuild
    the first messages, and program the hash there."""
    rnd = pp.curve.random_scalar
    pi = FSProof(c=rnd('c'), common=[rnd('z') for _ in range(2*pp.l + 7)],
                 bits=[(rnd('d'), rnd('d'), [[rnd('z') for _ in range(n)] for n in BRANCH_WITNESSES]) for _ in range(pp.l)])
    H.program(st, all_commitments(pp, st, pi), pi.c)
    return pi

# ---- the checks ----

def one_case(pp: Params, group, sender, depth: int) -> None:
    cv, l = pp.curve, pp.l
    ask, apk, mpk, msk, sigma, keys = group
    draft = scheme.prepare(pp, mpk, sigma, keys[sender], encode(sender, depth))
    st, w = replace(draft.stmt, tag=b"independent check"), draft.witness           # a non-empty tag
    H = ProofHash(cv)
    pi = prove(pp, st, w, H)
    assert verify(pp, st, pi, H)                                                    # completeness
    # the tag is part of what is proved: another tag, or none, does not verify
    assert not verify(pp, replace(st, tag=b"independent chech"), pi, H)
    assert not verify(pp, replace(st, tag=b""), pi, H)
    # and the package's own hash has the paper's layout: label, statement points, tag, first
    # messages, each a framed part. Built here from this file's ordering, not the package's.
    commitments = all_commitments(pp, st, pi)
    expected = cv.hash_to_scalar(pp.label(b"proof"), *statement_elements(st), st.tag, *commitments, nonzero=False)
    assert cv.is_zero(package_proof.challenge(pp, st, commitments) - expected)
    for misplaced in ([st.tag, *statement_elements(st), *commitments], [*statement_elements(st), *commitments, st.tag],
                      [*statement_elements(st), *commitments]):
        assert not cv.is_zero(package_proof.challenge(pp, st, commitments)
                              - cv.hash_to_scalar(pp.label(b"proof"), *misplaced, nonzero=False))
    # the package's implementation and this one accept each other's proofs under one hash
    shared = lambda pp_, st_, commitments: H(st_, commitments)
    theirs = package_proof.prove(pp, st, w, hash=shared)
    assert verify(pp, st, FSProof(c=theirs.c, common=list(theirs.common),
                                  bits=[(b.d1, b.d2, [list(z) for z in b.z]) for b in theirs.bits]), H)
    mine = package_proof.Proof(c=pi.c, common=tuple(pi.common),
                               bits=tuple(package_proof.BitProof(d1=d1, d2=d2, z=(tuple(zs[0]), tuple(zs[1]), tuple(zs[2]))) for d1, d2, zs in pi.bits))
    assert package_proof.verify(pp, st, mine, hash=shared)
    assert pi.field_elements() == 9*l + 8
    kinds = [type(e).__name__ for e in all_commitments(pp, st, pi)]
    g1 = sum(1 for k in kinds if 'G1' in k)
    assert (g1, len(kinds) - g1) == (3*l, 11*l + 5 if l else 7), (g1, len(kinds) - g1)
    # binding to the statement: another public key in the same class, another ciphertext
    other_pk = replace(st, pk=st.pk.scaled(cv.random_scalar('rho')))
    assert not verify(pp, other_pk, pi, H)
    other = scheme.prepare(pp, mpk, sigma, keys[sender], encode(sender, depth))
    assert not verify(pp, replace(st, ct=other.stmt.ct), pi, H)
    # any single response or challenge changed
    bump = cv.random_scalar('e')
    assert not verify(pp, st, replace(pi, common=[pi.common[0] + bump] + pi.common[1:]), H)
    assert not verify(pp, st, replace(pi, c=pi.c + bump), H)
    d1, d2, zs = pi.bits[0]
    assert not verify(pp, st, replace(pi, bits=[(d1 + bump, d2, zs)] + pi.bits[1:]), H)
    assert not verify(pp, st, replace(pi, bits=[(d1, d2, [[zs[0][0] + bump, zs[0][1]], zs[1], zs[2]])] + pi.bits[1:]), H)
    # simulation: no witness, hash programmed
    H2 = ProofHash(cv)
    assert verify(pp, st, simulate(pp, st, H2), H2)
    # extraction: same first messages, two root challenges
    # every mask and every simulated branch must repeat, so run the prover twice on a replayed tape
    tape: list[Scalar] = []
    def replaying(curve: Curve):
        position = itertools.count()
        original = curve.random_scalar
        def random_scalar(hint: str = 's', nonzero: bool = False) -> Scalar:
            i = next(position)
            if i == len(tape):
                tape.append(original(hint, nonzero))
            return tape[i]
        return random_scalar
    original = cv.random_scalar
    Ha, Hb = ProofHash(cv), ProofHash(cv)
    try:
        cv.random_scalar = replaying(cv)                # type: ignore[method-assign]
        pa = prove(pp, st, w, _Fixed(Ha, original('c')))
        cv.random_scalar = replaying(cv)                # type: ignore[method-assign]
        pb = prove(pp, st, w, _Fixed(Hb, original('c')))
    finally:
        cv.random_scalar = original                     # type: ignore[method-assign]
    assert all_commitments(pp, st, pa) == all_commitments(pp, st, pb) and not cv.is_zero(pa.c - pb.c)
    wc = [w.s, *w.mu[0], *w.b, *w.t, *w.f, *w.g]
    extracted = [(za - zb)/(pa.c - pb.c) for za, zb in zip(pa.common, pb.common)]
    assert all(cv.is_zero(e - x) for e, x in zip(extracted, wc))
    for i in range(l):
        da, db = (pa.bits[i][0], pa.bits[i][1], pa.c - pa.bits[i][0] - pa.bits[i][1]), (pb.bits[i][0], pb.bits[i][1], pb.c - pb.bits[i][0] - pb.bits[i][1])
        differing = [j for j in range(3) if not cv.is_zero(da[j] - db[j])]
        assert len(differing) == 1                      # the true branch: the others repeat their challenge
        j = differing[0]
        local = [(za - zb)/(da[j] - db[j]) for za, zb in zip(pa.bits[i][2][j], pb.bits[i][2][j])]
        assert cv.is_zero(local[0] - w.s)               # the anchor: the branch's s_i is the common s
        if j < 2:
            assert cv.is_zero(local[1] - w.t[i]) and w.b[i] == j        # the pinned opening is the common one

class _Fixed(ProofHash):
    """A proof hash that answers one given challenge to whatever it is asked."""
    def __init__(self, inner: ProofHash, answer: Scalar) -> None:
        super().__init__(inner.curve)
        self.answer = answer
    def __call__(self, st: Statement, commitments: Sequence[Point]) -> Scalar:
        return self.answer

def make_group(pp: Params):
    ask, apk = scheme.arb_setup(pp)
    mpk, msk = scheme.issuer_setup(pp)
    sigma = scheme.certify(pp, ask, mpk)
    keys = {b: scheme.issue(pp, msk, b) for b in itertools.product([0, 1], repeat=pp.l)}
    return ask, apk, mpk, msk, sigma, keys

def main() -> None:
    cases = 0
    for l in (1, 2, 3):
        pp = params(SymbolicCurve(), l)
        group = make_group(pp)
        for sender in itertools.product([0, 1], repeat=l):
            for depth in range(l + 1):
                one_case(pp, group, sender, depth)
                cases += 1
    print(f"symbolic curve: {cases} cases (every leaf and depth at 1, 2 and 3 id bits). In each: the honest proof")
    print("  verifies; it has 9l + 8 field elements and rebuilds 3l commitments in G1 and 11l + 5 in G2; it fails")
    print("  against another key of the same class, another ciphertext, and after any one change; a simulated")
    print("  proof verifies with the hash programmed; and two transcripts on the same first messages give back")
    print("  the witness, with each bit's local scalar equal to the common s and each pinned opening equal to")
    print("  the common one; and this implementation and the package's accept each other's proofs")
    try:
        from coterie.hazmat.curve.bn254 import BN254
    except ImportError:
        print("py_ecc is not installed: BN254 case skipped")
        return
    pp = params(BN254(), 2)
    group = make_group(pp)
    cv = pp.curve
    draft = scheme.prepare(pp, group[2], group[4], group[5][(0, 1)], encode((0, 1), 1))
    st, w = draft.stmt, draft.witness
    H = ProofHash(cv)
    pi = prove(pp, st, w, H)
    assert verify(pp, st, pi, H) and pi.field_elements() == 9*2 + 8
    assert not verify(pp, st, replace(pi, c=pi.c + 1), H)
    H2 = ProofHash(cv)
    assert verify(pp, st, simulate(pp, st, H2), H2)
    print("BN254, 2 id bits, one broadcast: the honest proof verifies (26 field elements), a changed one does not,")
    print("  and a simulated one verifies with the hash programmed")

if __name__ == "__main__":
    main()
