# paper/README.md sections 3.2 and 4.1: encoding a subtree, and the counting table.
#
# Members are the leaves of a binary tree. An id is l bits read from the root, and a member
# may only address subtrees on their own path.
#   key         y = (b_1, ..., b_l, 1)
#   ciphertext  x = (x_1, ..., x_l, x_n),  x_i = 1 - 2*b_i to pin bit i to the sender's own
#               value, 0 for don't care, x_n = number of pinned bits where the sender has a 1
#   <x, y'> = number of pinned bits where receiver y' differs from the sender
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from ..hazmat.curve import Scalar

Id = tuple[int, ...]            # the bits of a member's id
Mask = tuple[bool, ...]         # which id bits a sender pins


def key_vector(b: Sequence[Scalar]) -> tuple[Scalar, ...]:
    """y = (b_1, ..., b_l, 1)"""
    return (*b, 1)

def id_bits(y: Sequence[Scalar]) -> Id:
    """The id b of a key vector y = (b_1, ..., b_l, 1)"""
    b = tuple(y_i for y_i in y[:-1] if isinstance(y_i, int) and y_i in (0, 1))
    if len(b) != len(y) - 1 or y[-1] != 1:
        raise ValueError("not the key vector of an id")
    return b

def encode(b: Id, j: int) -> tuple[Scalar, ...]:
    """Encode(b, j) -> x, for the sender's id b and a depth j in 0..l"""
    assert 0 <= j <= len(b)
    return encode_pinned(b, tuple(i < j for i in range(len(b))))

def encode_pinned(b: Id, pinned: Mask) -> tuple[Scalar, ...]:
    """Encode for any choice of pinned bits. A prefix is what Encode produces; anything else is
    not a subtree, and exists so that tests can try it."""
    x = [1 - 2*b_i if p_i else 0 for b_i, p_i in zip(b, pinned)]        # 1, 2
    x_n = sum(b_i for b_i, p_i in zip(b, pinned) if p_i)                # 3
    return (*x, x_n)                                                    # 4

def is_prefix(pinned: Mask) -> bool:
    return all(pinned[i] or not pinned[i + 1] for i in range(len(pinned) - 1))

def agrees(a: Id, b: Id, pinned: Mask) -> bool:
    """a and b have the same bit at every pinned position."""
    return all(a_i == b_i for a_i, b_i, p_i in zip(a, b, pinned) if p_i)


# ---- the counting table (4.1) ----
# Every policy rests on one fact: for an accepted broadcast and an honestly issued key, <x, y'>
# is a COUNT. Each coordinate adds x_i*y'_i plus its branch's share of the constant x_n, and that
# has to be 0 or 1 for a receiver bit of 0 and of 1. A sum of such terms is zero only if every
# term is, so blocks whose tables pass `counts` combine by concatenation (AND).

@dataclass(frozen=True)
class Branch:
    name: str
    coefficient: int        # x_i
    share: int              # what choosing this branch adds to the constant coordinate x_n

    def contributes(self, receiver_bit: int) -> int:
        return self.coefficient*receiver_bit + self.share

def counts(table: Sequence[Branch]) -> bool:
    return all(branch.contributes(bit) in (0, 1) for branch in table for bit in (0, 1))

# The subtree policy, per id bit. Statement (e) lets the sender choose among exactly these.
PINNED_0 = Branch("pinned, sender's bit is 0", coefficient=1, share=0)
PINNED_1 = Branch("pinned, sender's bit is 1", coefficient=-1, share=1)
DONT_CARE = Branch("don't care", coefficient=0, share=0)
SUBTREE_TABLE = (PINNED_0, PINNED_1, DONT_CARE)
