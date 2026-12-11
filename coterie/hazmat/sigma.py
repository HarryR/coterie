# paper/README.md section 2.6 and its appendix on the proof transcript: the algebra of a
# proof of knowledge of a preimage under a linear map, F(w) = Y.
#
# A map is a list of equations, each "target = sum of [w_i]base". The same three operations
# serve the prover (first messages F(k)), the verifier and the simulator (F(z) - [d]Y), and a
# check that a witness fits (F(w) = Y). Nothing here hashes: the challenge is the caller's.
# A witness scalar that appears in equations in both G1 and G2 gets one response for both,
# which works because the groups have the same order.
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from .curve import Point, Scalar


@dataclass(frozen=True)
class Equation:
    target: Point                               # Y_j
    terms: tuple[tuple[int, Point], ...]        # (index of the witness scalar, base)


def evaluate(eq: Equation, w: Sequence[Scalar]) -> Point:
    """sum of [w_i]base over the terms of one equation"""
    index, base = eq.terms[0]
    total = base*w[index]
    for index, base in eq.terms[1:]:
        total = total + base*w[index]
    return total

def first_messages(eqs: Sequence[Equation], k: Sequence[Scalar]) -> list[Point]:
    """F(k), the commitment of an honest prover with masks k"""
    return [evaluate(eq, k) for eq in eqs]

def reconstruct(eqs: Sequence[Equation], z: Sequence[Scalar], d: Scalar) -> list[Point]:
    """F(z) - [d]Y: what the first messages must have been, given responses z and challenge d"""
    return [evaluate(eq, z) - eq.target*d for eq in eqs]

def holds(eqs: Sequence[Equation], w: Sequence[Scalar]) -> bool:
    """F(w) = Y"""
    return all(evaluate(eq, w) == eq.target for eq in eqs)
