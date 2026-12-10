#!/usr/bin/python3
# A second sender-side policy on the zipe.py base layer: how WIDELY a member may broadcast.
#
# Each member's key carries, next to the id bits b_1..b_l, clearance bits r_1..r_l set by
# the issuer. r_i = 1 means "may leave bit i unpinned". A junior with r = (0, 0, 1) can only
# address their own depth-2 subtree or themselves; a member with r = (1, 1, 1) can address
# the whole group. Receivers are unaffected: the ciphertext puts 0 on the clearance
# coordinates, so they never enter anyone's inner product.
#
#   key         y = (b_1..b_l, r_1..r_l, 1)
#   ciphertext  x = (x_1..x_l, 0..0, x_n)                  as in flow_zipe.py
#
# Per id bit the sender proves one of:
#   pinned, my bit is 0  |  pinned, my bit is 1            (as before)
#   don't care, and so is the next bit, AND my clearance bit for this position opens to 1
# and for every clearance coordinate, with no choice:  C = [s]W   (coefficient 0)
# Everything else (certificate, blinded key, "I am a recipient") is flow_zipe.py unchanged.
# The clearance bits are committed like the id bits: inside the one P, and one Q each.
import itertools
from coterie.common import Policy
from coterie.zipe import scale2, zipe_setup, zipe_keygen, zipe_decrypt
from coterie.flow_zipe import (Mask, ZBroadcast, ZWitness, dont_care, pinned_0, pinned_1, is_recipient,
                       commitments_open, S_opens, opens_to, zkey_blind_check, id_key, subtree_vector, sender_broadcast,
                       arbitrator_setup, arbitrator_certify, agrees, Branch, counts, SUBTREE_TABLE)
from coterie.spseq import spseq_verify
from coterie.zipe import ZIPE_MPK, zipe_mpk_from_vector

# Counting table (draft 4.1): a clearance coordinate always carries coefficient 0, so it adds
# nothing to <x, y'> whatever the receiver's clearance bit is. The id bits keep SUBTREE_TABLE.
CLEARANCE_TABLE = (Branch("clearance coordinate", coefficient=0, share=0),)
assert counts(CLEARANCE_TABLE) and counts(SUBTREE_TABLE)

def clearance_vector(sender: Policy, pinned: Mask) -> list:
    x = subtree_vector(sender, pinned)
    return x[:-1] + [0] * len(sender) + [x[-1]]

def cleared(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, j: int) -> bool:
    """The commitment for key coordinate j opens to 1."""
    return opens_to(b.shown, w.opening, j, 1)

def clearance_statement(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, l: int) -> bool:
    def free(i: int) -> bool:
        return i >= l or dont_care(mpk, b.ct, i, w.s)
    return (b.ct.C0 == scale2(mpk.A, w.s)
            and commitments_open(mpk, b.shown, w.opening)
            and S_opens(mpk, b.shown, w.opening)
            and is_recipient(mpk, b, w)
            and all(dont_care(mpk, b.ct, l + i, w.s) for i in range(l))
            and all(pinned_0(mpk, b, w, i) or pinned_1(mpk, b, w, i)
                    or (free(i) and free(i + 1) and cleared(mpk, b, w, l + i))
                    for i in range(l)))

def clearance_test(l: int = 3) -> None:
    ask, apk = arbitrator_setup(2*l)                    # 2l committed coordinates plus the constant
    msk, mpk = zipe_setup(2*l + 1)
    cert = arbitrator_certify(ask, mpk)
    ids: list[Policy] = list(itertools.product([0, 1], repeat=l))
    # clearances are suffixes: may unpin from position j onwards
    levels: list[Policy] = [tuple(1 if i >= j else 0 for i in range(l)) for j in range(l + 1)]
    masks: list[Mask] = list(itertools.product([True, False], repeat=l))
    receivers = {b: zipe_keygen(msk, id_key(b + levels[0])) for b in ids}

    n = accepted = 0
    sender = ids[5 % len(ids)]
    for level in levels:
        bits = sender + level
        key = zipe_keygen(msk, id_key(bits))
        for pinned in masks:
            b, w, derived = sender_broadcast(mpk, cert, key, bits, clearance_vector(sender, pinned))
            mpk2 = zipe_mpk_from_vector(b.mpk)
            ok = (spseq_verify(apk, b.mpk, b.cert) and zkey_blind_check(mpk2, b.shown)
                  and clearance_statement(mpk2, b, w, l))
            is_prefix = all(pinned[i] or not pinned[i + 1] for i in range(l - 1))
            allowed = is_prefix and all(pinned[i] or level[i] == 1 for i in range(l))
            assert ok == allowed, (level, pinned)
            for r_id, r_key in receivers.items():
                assert (zipe_decrypt(r_key, b.ct) == derived) == agrees(r_id, sender, pinned)
            n += 1
            accepted += ok
    print(f"l={l}: {n} broadcasts over {len(levels)} clearance levels, {accepted} accepted. Accepted iff "
          f"the pinned bits are a prefix and every unpinned bit is cleared; receivers unaffected")

    # using a clearance coordinate to smuggle in an extra condition is rejected
    bits = sender + levels[0]
    x = clearance_vector(sender, (True,) * l)
    x[l] = 1
    b, w, _ = sender_broadcast(mpk, cert, zipe_keygen(msk, id_key(bits)), bits, x)
    assert not clearance_statement(zipe_mpk_from_vector(b.mpk), b, w, l)
    print("non-zero coefficient on a clearance coordinate: rejected")

if __name__ == "__main__":
    clearance_test()
