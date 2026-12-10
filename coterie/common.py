#!/usr/bin/python3
# Helpers shared by everything in sketch/: scalar and policy aliases, fresh symbols, and two
# small folds.
import itertools
from typing import Any, Iterable, Sequence
from sympy import symbols
from .type3 import GT, GTElement

# Exponent in Fp: a sympy expression or an int. sympy's operators are untyped, so scalar
# arithmetic is not checked, only where scalars flow.
Scalar = Any
Policy = tuple[int, ...]    # bits, 1s and 0s

_counter = itertools.count()

def secret(name: str) -> Scalar:
    """Fresh symbolic scalar"""
    return symbols(f'{name}{next(_counter)}')

def inner_prod(x: Sequence[Scalar], y: Sequence[Scalar]) -> Scalar:
    return sum(a*b for a, b in zip(x, y))

def gt_prod(terms: Iterable[GTElement]) -> GTElement:
    out = GT(0)
    for t in terms:
        out = out * t
    return out
