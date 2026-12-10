#!/usr/bin/python3
# Both kinds of policy at once, on the zipe.py base layer.
#
#   a policy the ISSUER puts in the key:    channel bits k. The key reads a broadcast only if
#                                           every channel the key requires is switched on in it
#                                           (the original bitwise rule: key bits within ciphertext bits)
#   a policy the SENDER puts in the ciphertext:  a subtree of member ids, as in flow_zipe.py
#
# A member decrypts iff BOTH hold. The two tests are each a count of failures, and a sum of
# two counts is zero only if both are, so the vectors are simply laid side by side:
#
#   key         y = (b_1..b_l | kappa_1..kappa_m | 1)        kappa: channel bits in the key
#   ciphertext  x = (x_1..x_l | 1-gamma_1..1-gamma_m | x_n)  gamma: channels switched on
#   <x, y> = (pinned id bits the receiver gets wrong) + (channels the key requires that are off)
#
# So the cost is l + m + 1 coordinates: the lengths add.
#
# Sender-side rules, both checked by the arbitrator:
#   id part       a subtree on my own path (pin to my bit, or don't care with the rest)
#   channel part  I may only switch on channels I hold. Per channel, one of:
#                   off:                  C_j = [s](W_j + U)
#                   on, and I hold it:    C_j = [s]W_j  and Q_j opens to 1
# "I am a recipient" is now stated on the id part only: a sender who switches on fewer
# channels than their own key requires is allowed to, and will not be able to read it back.
# That statement needs a G2 commitment to the id bits alone, so the key's bits are committed
# as two sums, P_id and P_channels, where flow_zipe.py has one. Two more elements of G2.
import itertools
from coterie.common import Policy, Scalar
from coterie.zipe import ZIPE_MPK, add2, scale2, zipe_setup, zipe_keygen, zipe_decrypt, zipe_mpk_from_vector
from coterie.flow_zipe import (Mask, ZBroadcast, ZWitness, dont_care, pinned_0, pinned_1, is_recipient, commitments_open, S_opens,
                       opens_to, zkey_blind_check, id_key, subtree_vector, sender_broadcast, arbitrator_certify, agrees,
                       Branch, counts, SUBTREE_TABLE)
from coterie.spseq import spseq_keygen, spseq_verify

# Counting table (draft 4.1) for a channel coordinate: coefficient 1 - gamma_j, no share of the
# constant. A channel that is off adds 1 for a key that requires it, and nothing otherwise.
CHANNEL_TABLE = (Branch("channel off", coefficient=1, share=0), Branch("channel on", coefficient=0, share=0))
assert counts(CHANNEL_TABLE) and counts(SUBTREE_TABLE)

def dual_vector(sender: Policy, pinned: Mask, channels: Policy) -> list[Scalar]:
    x = subtree_vector(sender, pinned)
    return x[:-1] + [1 - c_j for c_j in channels] + [x[-1]]

def holds(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, j: int) -> bool:
    return opens_to(b.shown, w.opening, j, 1)

def dual_statement(mpk: ZIPE_MPK, b: ZBroadcast, w: ZWitness, l: int, m: int) -> bool:
    def free(i: int) -> bool:
        return i >= l or dont_care(mpk, b.ct, i, w.s)
    def channel_off(j: int) -> bool:
        return b.ct.C[j] == scale2(add2(mpk.WA[j], mpk.UA), w.s)
    def channel_on_and_held(j: int) -> bool:
        return dont_care(mpk, b.ct, j, w.s) and holds(mpk, b, w, j)
    return (b.ct.C0 == scale2(mpk.A, w.s)
            and commitments_open(mpk, b.shown, w.opening)
            and S_opens(mpk, b.shown, w.opening)
            and is_recipient(mpk, b, w, [0])
            and all(pinned_0(mpk, b, w, i) or pinned_1(mpk, b, w, i) or (free(i) and free(i + 1)) for i in range(l))
            and all(channel_off(j) or channel_on_and_held(j) for j in range(l, l + m)))

def dual_test(l: int = 2, m: int = 2) -> None:
    n = l + m + 1
    ask, apk = spseq_keygen(2*n + 5)
    msk, mpk = zipe_setup(n)
    cert = arbitrator_certify(ask, mpk)
    ids: list[Policy] = list(itertools.product([0, 1], repeat=l))
    chans: list[Policy] = list(itertools.product([0, 1], repeat=m))
    masks: list[Mask] = list(itertools.product([True, False], repeat=l))
    receivers = {(b, k): zipe_keygen(msk, id_key(b + k)) for b in ids for k in chans}

    count = accepted = 0
    sender_id = ids[1]
    for sender_k in [(1, 0), (1, 1)]:
        bits = sender_id + sender_k
        key = receivers[(sender_id, sender_k)]
        for pinned in masks:
            for c in chans:
                bc, w, derived = sender_broadcast(mpk, cert, key, bits, dual_vector(sender_id, pinned, c), sizes=[l, m])
                mpk2 = zipe_mpk_from_vector(bc.mpk)
                ok = (spseq_verify(apk, bc.mpk, bc.cert) and zkey_blind_check(mpk2, bc.shown)
                      and dual_statement(mpk2, bc, w, l, m))
                is_prefix = all(pinned[i] or not pinned[i + 1] for i in range(l - 1))
                within = all(k_j == 1 for k_j, c_j in zip(sender_k, c) if c_j == 1)
                assert ok == (is_prefix and within), (sender_k, pinned, c)
                for (r_id, r_k), r_key in receivers.items():
                    required_on = all(c_j == 1 for k_j, c_j in zip(r_k, c) if k_j == 1)
                    assert (zipe_decrypt(r_key, bc.ct) == derived) == (agrees(r_id, sender_id, pinned) and required_on)
                count += 1
                accepted += ok
    print(f"l={l} id bits, m={m} channels, {n} coordinates: {count} broadcasts, {accepted} accepted.\n"
          f"  receiver decrypts iff they are in the addressed subtree AND every channel their key requires is on\n"
          f"  arbitrator accepts iff the subtree is on the sender's path AND the sender holds every channel switched on")

if __name__ == "__main__":
    dual_test()
