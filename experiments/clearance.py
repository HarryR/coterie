#!/usr/bin/python3
# A second sender-side policy on the base layer: how WIDELY a member may broadcast.
#
# Each member's key carries, next to the id bits b_1..b_l, clearance bits r_1..r_l set by
# the issuer. r_i = 1 means "may leave bit i unpinned". A junior with r = (0, 0, 1) can only
# address their own depth-2 subtree or themselves; a member with r = (1, 1, 1) can address
# the whole group. Receivers are unaffected: the ciphertext puts 0 on the clearance
# coordinates, so they never enter anyone's inner product.
#
#   key         y = (b_1..b_l, r_1..r_l, 1)
#   ciphertext  x = (x_1..x_l, 0..0, x_n)                  as in coterie/construction/policy.py
#
# Per id bit the sender proves one of:
#   pinned, my bit is 0  |  pinned, my bit is 1            (as before)
#   don't care, and so is the next bit, AND my clearance bit for this position opens to 1
# and for every clearance coordinate, with no choice:  C = [s]W   (coefficient 0)
# Everything else (certificate, blinded key, "I am a recipient") is coterie/construction/scheme.py unchanged.
# The clearance bits are committed like the id bits: inside the one P, and one Q each.
import itertools
from coterie.construction import scheme
from coterie.hazmat import sig, zipe
from coterie.hazmat.curve import Scalar
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import Params, params
from coterie.construction.policy import SUBTREE_TABLE, Branch, Id, Mask, agrees, counts, encode_pinned, is_prefix, key_vector
from coterie.construction.proof import (Statement, Witness, blocks_of, dont_care, opened, opens_to, pinned_0, pinned_1,
                                        rel_a, rel_b, rel_c, rel_d)

# Counting table (draft 4.1): a clearance coordinate always carries coefficient 0, so it adds
# nothing to <x, y'> whatever the receiver's clearance bit is. The id bits keep SUBTREE_TABLE.
CLEARANCE_TABLE = (Branch("clearance coordinate", coefficient=0, share=0),)
assert counts(CLEARANCE_TABLE) and counts(SUBTREE_TABLE)

def clearance_vector(sender: Id, pinned: Mask) -> list[Scalar]:
    x = encode_pinned(sender, pinned)
    return [*x[:-1], *[0]*len(sender), x[-1]]

def cleared(pp: Params, stmt: Statement, w: Witness, j: int) -> bool:
    """The commitment for key coordinate j opens to 1."""
    return opens_to(pp, stmt, w, j, 1)

def clearance_statement(pp: Params, stmt: Statement, w: Witness, l: int) -> bool:
    blocks = blocks_of([2*l])
    def free(i: int) -> bool:
        return i >= l or dont_care(pp, stmt, w, i)
    return (rel_a(pp, stmt, w)
            and rel_b(pp, stmt, w, blocks)
            and rel_c(pp, stmt, w)
            and rel_d(pp, stmt, w, blocks)
            and all(dont_care(pp, stmt, w, l + i) for i in range(l))
            and all(pinned_0(pp, stmt, w, i) or pinned_1(pp, stmt, w, i)
                    or (free(i) and free(i + 1) and cleared(pp, stmt, w, l + i))
                    for i in range(l)))

def clearance_proofs(l: int):
    """The transcript for this policy is not written. This stand-in opens the witness, so
    ArbCheck and Receive run unchanged with the clearance statements in place of (e)."""
    return opened("clearance, witness in the clear", lambda pp, stmt, w: clearance_statement(pp, stmt, w, l))

def clearance_test(l: int = 3) -> None:
    pp = params(SymbolicCurve(), l)
    n_coords = 2*l + 1                                  # 2l committed coordinates plus the constant
    ask, apk = sig.keygen(pp, 2*n_coords + 5)
    mpk, msk = zipe.setup(pp, n_coords)
    sigma = scheme.certify(pp, ask, mpk)
    ids: list[Id] = list(itertools.product([0, 1], repeat=l))
    # clearances are suffixes: may unpin from position j onwards
    levels: list[Id] = [tuple(1 if i >= j else 0 for i in range(l)) for j in range(l + 1)]
    masks: list[Mask] = list(itertools.product([True, False], repeat=l))
    receivers = {b: zipe.keygen(pp, msk, key_vector(b + levels[0])) for b in ids}
    proofs = clearance_proofs(l)

    n = accepted = 0
    sender = ids[5 % len(ids)]
    for level in levels:
        key = zipe.keygen(pp, msk, key_vector(sender + level))
        for pinned in masks:
            z = pp.curve.random_scalar('z')
            beta, sent = scheme.broadcast_vector(pp, mpk, sigma, key, clearance_vector(sender, pinned), z=z, proofs=proofs)
            K = zipe.derived_point(pp, mpk, z)
            ok = scheme.arb_check(pp, apk, beta, proofs=proofs)
            allowed = is_prefix(pinned) and all(pinned[i] or level[i] == 1 for i in range(l))
            assert ok == allowed, (level, pinned)
            for r_id, r_key in receivers.items():
                reads = agrees(r_id, sender, pinned)
                assert (zipe.dec(pp, r_key, beta.ct) == K) == reads
                # a member's own Receive, against their own issuer's key, under this policy's verifier
                got = scheme.receive(pp, mpk, r_key, beta.for_members(), proofs=proofs)
                assert got == (sent if reads and allowed else None), (level, pinned, r_id)
            n += 1
            accepted += ok
    print(f"l={l}: {n} broadcasts over {len(levels)} clearance levels, {accepted} accepted. Accepted iff "
          f"the pinned bits are a prefix and every unpinned bit is cleared; receivers unaffected,\n"
          f"  and a member's own Receive outputs the sender's key iff they are in the subtree and the broadcast is allowed")

    # using a clearance coordinate to smuggle in an extra condition is rejected
    x = clearance_vector(sender, (True,) * l)
    x[l] = 1
    beta, _ = scheme.broadcast_vector(pp, mpk, sigma, zipe.keygen(pp, msk, key_vector(sender + levels[0])), x, proofs=proofs)
    assert not scheme.arb_check(pp, apk, beta, proofs=proofs)
    print("non-zero coefficient on a clearance coordinate: rejected")

if __name__ == "__main__":
    clearance_test()
