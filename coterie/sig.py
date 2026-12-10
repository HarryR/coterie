# paper/DRAFTv2.md section 2.3: the arbitrator's certificate.
#
# Signatures on equivalence classes, ePrint 2014/944 (Fuchsbauer, Hanser, Slamanig), with the
# groups arranged so the message is a vector M in G2^h. A signature on M can be adapted by
# anyone to a signature on [rho]M, and the adapted signature is distributed like a fresh one.
from __future__ import annotations
from dataclasses import dataclass
from typing import Sequence
from .curve import G1Point, G2Point, Scalar
from .params import Params
from .zipe import product, total

SigningKey = tuple[Scalar, ...]         # ask = (alpha_1, ..., alpha_h)
VerifyKey = tuple[G1Point, ...]         # apk = (X_1, ..., X_h)
Message = Sequence[G2Point]             # M in G2^h

@dataclass(frozen=True)
class Signature:
    Z: G2Point
    Y1: G1Point
    Y2: G2Point


def keygen(pp: Params, h: int) -> tuple[SigningKey, VerifyKey]:
    """Sig.KeyGen(h) -> (ask, apk)"""
    cv = pp.curve
    alpha = tuple(cv.random_scalar('alpha', nonzero=True) for _ in range(h))    # 1
    X = tuple(cv.G1*alpha_i for alpha_i in alpha)                               # 2
    return alpha, X                                                             # 3, 4

def sign(pp: Params, ask: SigningKey, M: Message) -> Signature:
    """Sig.Sign(ask, M) -> sigma"""
    cv = pp.curve
    assert len(ask) == len(M)
    phi = cv.random_scalar('phi', nonzero=True)                                 # 1
    Z = total(M_i*alpha_i for alpha_i, M_i in zip(ask, M))*phi                  # 2
    Y1 = cv.G1*(1/phi)                                                          # 3
    Y2 = cv.G2*(1/phi)                                                          # 4
    return Signature(Z=Z, Y1=Y1, Y2=Y2)                                         # 5

def verify(pp: Params, apk: VerifyKey, M: Message, sigma: Signature) -> bool:
    """Sig.Verify(apk, M, sigma) -> ok or bottom"""
    cv = pp.curve
    # the message space excludes the identity: without this an all-identity vector verifies
    # under any key
    if len(M) != len(apk) or any(M_i.is_identity() for M_i in M) or sigma.Y1.is_identity():     # 1
        return False
    if product(cv.pairing(X_i, M_i) for X_i, M_i in zip(apk, M)) != cv.pairing(sigma.Y1, sigma.Z):  # 2
        return False
    if cv.pairing(sigma.Y1, cv.G2) != cv.pairing(cv.G1, sigma.Y2):              # 3
        return False
    return True                                                                 # 4

def adapt(pp: Params, M: Message, sigma: Signature, rho: Scalar) -> tuple[tuple[G2Point, ...], Signature]:
    """Sig.Adapt(M, sigma, rho) -> (M', sigma'), for rho in Z_q^x"""
    psi = pp.curve.random_scalar('psi', nonzero=True)                           # 1
    M_ = tuple(M_i*rho for M_i in M)                                            # 2
    Z_ = sigma.Z*(psi*rho)                                                      # 3
    Y1_ = sigma.Y1*(1/psi)                                                      # 4
    Y2_ = sigma.Y2*(1/psi)                                                      # 5
    return M_, Signature(Z=Z_, Y1=Y1_, Y2=Y2_)                                  # 6

