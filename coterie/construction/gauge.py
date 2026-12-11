# Statements a sender can prove about its own broadcast, to those who can read it.
#
# paper/README.md, "Gauges: showing reach and origin" (the algorithms) and "What a gauge proves and what
# it reveals" (the proofs).
#
# A recipient who accepts a broadcast learns that some member of their issuer sent it and that
# they are in its audience. They do not learn how wide the audience is or where in the tree the
# sender sits: a note from a teammate to the team looks like a note from anyone to everyone.
# A sender can choose to show more, by proving one of three statements:
#
#   no wider than level k        the first k id bits are pinned: the audience, and so the
#                                sender, is inside the recipient's level-k group
#   at least as wide as level k  bit k+1 is a don't-care: the recipient's whole level-k group
#                                can read the broadcast
#   origin, to level k           the sender's first k id bits are these
#
# Level 0 is everyone under the issuer and level l is one member. The first two are about the
# ciphertext and are one equal-exponent proof each, with the encryption scalar s as witness:
# only the sender has it. The statement of the sender's proof forces pinned positions to form a
# prefix, so one coordinate is enough. The third opens one fixed combination of the first k
# committed id bits Q_i, which the sender's proof ties to the sender's key.
#
# Each statement is the sender's choice, and it may prove less than the truth: sending to the
# team while showing only "no wider than the division" keeps it anonymous within the division.
# What a statement shows it shows to everyone it is given to, and it can be passed on.
#
# These proofs are meant to travel inside the application's encrypted message, which the
# sender's proof is bound to (Statement.tag). Their own hash therefore covers the broadcast's
# statement but not the tag: it could not, since they are part of it.
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from ..hazmat.curve import Scalar
from ..hazmat.params import Params
from ..hazmat.zipe import Vec2, add, scale, sub
from .proof import Statement, Witness, statement_points


@dataclass(frozen=True)
class EqualExponent:
    """A proof that C_0 = [s]A' and C_i = [s]B for one s, as a challenge and a response."""
    c: Scalar
    z: Scalar


def _base(stmt: Statement, i: int, x: int) -> Vec2:
    """The base a coordinate with coefficient x is built on: [x]U' + W_i'. The coefficient is
    +1, -1 or 0, so this is an addition, a subtraction or nothing: no scalar multiplication."""
    W_i = stmt.pk.W[i]
    return add(W_i, stmt.pk.U) if x == 1 else sub(W_i, stmt.pk.U) if x == -1 else W_i

def _challenge(pp: Params, stmt: Statement, kind: bytes, i: int, x: int, R0: Vec2, R1: Vec2) -> Scalar:
    """The hash names the exact relation proved: which kind, which coordinate, and which of the
    three coefficients (+1, -1 or 0, as one byte 1, 2 or 0), then the broadcast's statement and
    the two first messages. The tag is left out on purpose: see the top of the file."""
    coefficient = bytes([{1: 1, -1: 2, 0: 0}[x]])
    return pp.curve.hash_to_scalar(pp.label(b"gauge"), kind, i.to_bytes(2, 'little'), coefficient,
                                   *statement_points(stmt), *R0, *R1, nonzero=False)

def _prove(pp: Params, stmt: Statement, s: Scalar, kind: bytes, i: int, x: int) -> EqualExponent:
    r = pp.curve.random_scalar('r')         # uniform and fresh: s is also the witness of the sender's proof
    B = _base(stmt, i, x)
    c = _challenge(pp, stmt, kind, i, x, scale(stmt.pk.A, r), scale(B, r))
    return EqualExponent(c=c, z=r + c*s)

def _verify(pp: Params, stmt: Statement, proof: EqualExponent, kind: bytes, i: int, x: int) -> bool:
    B = _base(stmt, i, x)
    R0 = sub(scale(stmt.pk.A, proof.z), scale(stmt.ct.C0, proof.c))
    R1 = sub(scale(B, proof.z), scale(stmt.ct.C[i], proof.c))
    return pp.curve.is_zero(_challenge(pp, stmt, kind, i, x, R0, R1) - proof.c)


def prove_no_wider(pp: Params, stmt: Statement, w: Witness, k: int) -> EqualExponent:
    """ "The audience is no wider than level k", for 1 <= k <= l: id bit k is pinned to the
    sender's bit. If it is not, the proof does not verify."""
    if not 1 <= k <= pp.l:
        raise ValueError(f"a level is between 1 and {pp.l}")
    return _prove(pp, stmt, w.s, b"no wider", k - 1, 1 - 2*int(w.b[k - 1]))     # type: ignore[arg-type]

def verify_no_wider(pp: Params, stmt: Statement, bit: int, k: int, proof: EqualExponent) -> bool:
    """Checked by a recipient with `bit`, their own k-th id bit: inside the audience it equals
    the sender's. `stmt` is the statement the recipient verified on receipt.

    Anyone who has the statement can try both values of `bit`, so a proof that is passed on
    tells its holder that bit of the target, whether or not they could read the broadcast."""
    return 1 <= k <= pp.l and bit in (0, 1) and _verify(pp, stmt, proof, b"no wider", k - 1, 1 - 2*bit)

def prove_at_least_as_wide(pp: Params, stmt: Statement, w: Witness, k: int) -> EqualExponent:
    """ "The audience is at least as wide as level k", for 0 <= k < l: id bit k+1 is a
    don't-care. If it is pinned, the proof does not verify."""
    if not 0 <= k < pp.l:
        raise ValueError(f"a level is between 0 and {pp.l - 1}")
    return _prove(pp, stmt, w.s, b"at least as wide", k, 0)

def verify_at_least_as_wide(pp: Params, stmt: Statement, k: int, proof: EqualExponent) -> bool:
    """Needs no id bit, so anyone holding the statement's public key can check it."""
    return 0 <= k < pp.l and _verify(pp, stmt, proof, b"at least as wide", k, 0)

# Both suites' group order q is above 2^253, so a prefix of up to 253 bits, read as a binary
# number, is a different scalar for every prefix. The origin check relies on that.
MAX_ORIGIN_LEVEL = 253

def open_origin(pp: Params, w: Witness, k: int) -> tuple[tuple[int, ...], Scalar]:
    """ "My first k id bits are these", for 1 <= k <= l: the bits, and ONE scalar
    T = sum_{i<=k} 2^(k-i) t_i, which opens sum_{i<=k} [2^(k-i)]Q_i to the prefix read as a
    binary number, first bit most significant. No single commitment is opened, so a proof to
    level k cannot be cut down to one for a shorter prefix."""
    if not 1 <= k <= min(pp.l, MAX_ORIGIN_LEVEL):
        raise ValueError(f"a level is between 1 and {min(pp.l, MAX_ORIGIN_LEVEL)}")
    T: Scalar = 0
    for t_i in w.t[:k]:
        T = 2*T + t_i
    return tuple(int(b) for b in w.b[:k]), T                                    # type: ignore[arg-type]

def verify_origin(pp: Params, stmt: Statement, bits: Sequence[int], T: Scalar) -> bool:
    """The commitments combined are the SAME Q_i the sender's proof was verified with: that is
    what ties the bits shown to the credential used. Their weights 2^(k-i) are fixed, so the
    check needs no hash: k doublings and additions, and one full multiplication by T."""
    cv = pp.curve
    k = len(bits)
    if not (len(stmt.Q) == pp.l and 1 <= k <= min(pp.l, MAX_ORIGIN_LEVEL) and all(b in (0, 1) for b in bits)):
        return False
    combined, prefix = stmt.Q[0], bits[0]
    for Q_i, b_i in zip(stmt.Q[1:k], bits[1:]):
        combined, prefix = combined + combined + Q_i, 2*prefix + b_i
    return combined == cv.G1*prefix + pp.H*T
