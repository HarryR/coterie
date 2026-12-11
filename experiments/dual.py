#!/usr/bin/python3
# Both kinds of policy at once, on the base layer.
#
#   a policy the ISSUER puts in the key:    channel bits k. The key reads a broadcast only if
#                                           every channel the key requires is switched on in it
#                                           (the original bitwise rule: key bits within ciphertext bits)
#   a policy the SENDER puts in the ciphertext:  a subtree of member ids, as in coterie/construction/policy.py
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
# as two sums, P_id and P_channels, where coterie/construction/scheme.py has one. Two more elements of G2.
import itertools
from coterie.construction import scheme
from coterie.hazmat import sig, zipe
from coterie.hazmat.curve import Scalar
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import Params, params
from coterie.construction.policy import SUBTREE_TABLE, Branch, Id, Mask, agrees, counts, encode_pinned, is_prefix, key_vector
from coterie.construction.proof import (Statement, Witness, blocks_of, dont_care, opened, opens_to, pinned_0, pinned_1,
                                        rel_a, rel_b, rel_c, rel_d)
from coterie.hazmat.zipe import add, scale

# Counting table (draft 4.1) for a channel coordinate: coefficient 1 - gamma_j, no share of the
# constant. A channel that is off adds 1 for a key that requires it, and nothing otherwise.
CHANNEL_TABLE = (Branch("channel off", coefficient=1, share=0), Branch("channel on", coefficient=0, share=0))
assert counts(CHANNEL_TABLE) and counts(SUBTREE_TABLE)

def dual_vector(sender: Id, pinned: Mask, channels: Id) -> list[Scalar]:
    x = encode_pinned(sender, pinned)
    return [*x[:-1], *[1 - c_j for c_j in channels], x[-1]]

def holds(pp: Params, stmt: Statement, w: Witness, j: int) -> bool:
    return opens_to(pp, stmt, w, j, 1)

def dual_statement(pp: Params, stmt: Statement, w: Witness, l: int, m: int) -> bool:
    blocks = blocks_of([l, m])
    def free(i: int) -> bool:
        return i >= l or dont_care(pp, stmt, w, i)
    def channel_off(j: int) -> bool:
        return stmt.ct.C[j] == scale(add(stmt.pk.W[j], stmt.pk.U), w.s)
    def channel_on_and_held(j: int) -> bool:
        return dont_care(pp, stmt, w, j) and holds(pp, stmt, w, j)
    return (rel_a(pp, stmt, w)
            and rel_b(pp, stmt, w, blocks)
            and rel_c(pp, stmt, w)
            and rel_d(pp, stmt, w, blocks, [0])         # "I am a recipient" on the id block only
            and all(pinned_0(pp, stmt, w, i) or pinned_1(pp, stmt, w, i) or (free(i) and free(i + 1)) for i in range(l))
            and all(channel_off(j) or channel_on_and_held(j) for j in range(l, l + m)))

def dual_proofs(l: int, m: int):
    """The transcript for this policy is not written. This stand-in opens the witness, so
    ArbCheck and Receive run unchanged with the id and channel statements in place of (d), (e)."""
    return opened("subtree and channels, witness in the clear", lambda pp, stmt, w: dual_statement(pp, stmt, w, l, m))

def dual_test(l: int = 2, m: int = 2) -> None:
    pp = params(SymbolicCurve(), l)
    n = l + m + 1
    ask, apk = sig.keygen(pp, 2*n + 5)
    mpk, msk = zipe.setup(pp, n)
    sigma = scheme.certify(pp, ask, mpk)
    ids: list[Id] = list(itertools.product([0, 1], repeat=l))
    chans: list[Id] = list(itertools.product([0, 1], repeat=m))
    masks: list[Mask] = list(itertools.product([True, False], repeat=l))
    receivers = {(b, k): zipe.keygen(pp, msk, key_vector(b + k)) for b in ids for k in chans}
    proofs = dual_proofs(l, m)

    count = accepted = 0
    sender_id = ids[1]
    for sender_k in [(1, 0), (1, 1)]:
        key = receivers[(sender_id, sender_k)]
        for pinned in masks:
            for c in chans:
                z = pp.curve.random_scalar('z')
                beta, sent = scheme.broadcast_vector(pp, mpk, sigma, key, dual_vector(sender_id, pinned, c), sizes=[l, m], z=z,
                                                     proofs=proofs)
                K = zipe.derived_point(pp, mpk, z)
                ok = scheme.arb_check(pp, apk, beta, proofs=proofs)
                within = all(k_j == 1 for k_j, c_j in zip(sender_k, c) if c_j == 1)
                assert ok == (is_prefix(pinned) and within), (sender_k, pinned, c)
                for (r_id, r_k), r_key in receivers.items():
                    required_on = all(c_j == 1 for k_j, c_j in zip(r_k, c) if k_j == 1)
                    reads = agrees(r_id, sender_id, pinned) and required_on
                    assert (zipe.dec(pp, r_key, beta.ct) == K) == reads
                    # a member's own Receive, against their own issuer's key, under this policy's verifier
                    got = scheme.receive(pp, mpk, r_key, beta.for_members(), proofs=proofs)
                    assert got == (sent if reads and ok else None), (sender_k, pinned, c, r_id, r_k)
                count += 1
                accepted += ok
    print(f"l={l} id bits, m={m} channels, {n} coordinates: {count} broadcasts, {accepted} accepted.\n"
          f"  receiver decrypts iff they are in the addressed subtree AND every channel their key requires is on\n"
          f"  arbitrator accepts iff the subtree is on the sender's path AND the sender holds every channel switched on\n"
          f"  a member's own Receive outputs the sender's key iff they can read it AND the arbitrator would accept it")

if __name__ == "__main__":
    dual_test()
