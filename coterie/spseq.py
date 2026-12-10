#!/usr/bin/python3
# Signatures on equivalence classes, https://eprint.iacr.org/2014/944
#  - by Georg Fuchsbauer, Christian Hanser and Daniel Slamanig
# A signature on a vector M adapts, without the signing key, to any scalar multiple mu*M.
#
# Groups are swapped relative to the paper so the messages are vectors in G2, which is
# where the c3 public key lives. This is the arbitrator's certificate on an issuer.
"""
In DRAFTv2.md's notation (2.3), where the scheme is written additively:
ask = (alpha_1, ..., alpha_h)                           // spseq_keygen; x in the code
apk = (X_i = [alpha_i]G1)                               // G1
sig = (Z = [phi] sum [alpha_i]M_i, Y1 = [1/phi]G1, Y2 = [1/phi]G2)      // phi is y in the code
Sig.Verify: prod e(X_i, M_i) == e(Y1, Z)  and  e(Y1, G2) == e(G1, Y2)   // and no identity among M_i, Y1
Sig.Adapt (spseq_chgrep): M' = [rho]M, sig' = ([psi*rho]Z, [1/psi]Y1, [1/psi]Y2)   // rho is mu in the code
"""
from dataclasses import dataclass
from .type3 import G1, G2, pairing, G1Element, G2Element
from .common import Scalar, secret, gt_prod

SPSEQ_SK = list[Scalar]
SPSEQ_PK = list[G1Element]
SPSEQ_Msg = list[G2Element]

@dataclass
class SPSEQ_Sig:
    Z: G2Element
    Y1: G1Element
    Y2: G2Element

def spseq_keygen(n: int) -> tuple[SPSEQ_SK, SPSEQ_PK]:
    x: SPSEQ_SK = [secret('x') for _ in range(n)]
    return x, [G1(x_i) for x_i in x]

def spseq_sign(sk: SPSEQ_SK, M: SPSEQ_Msg) -> SPSEQ_Sig:
    assert len(sk) == len(M)
    y = secret('y')
    Z = M[0]*sk[0]
    for x_i, M_i in zip(sk[1:], M[1:]):
        Z = Z + M_i*x_i
    return SPSEQ_Sig(Z=Z*y, Y1=G1(1/y), Y2=G2(1/y))

def spseq_verify(pk: SPSEQ_PK, M: SPSEQ_Msg, sig: SPSEQ_Sig) -> bool:
    if len(pk) != len(M):
        return False
    # the paper's message space excludes the identity. Without this an all-identity vector
    # verifies under any key
    if any(M_i.is_identity() for M_i in M) or sig.Y1.is_identity():
        return False
    lhs = gt_prod(pairing(X_i, M_i) for X_i, M_i in zip(pk, M))
    return (lhs == pairing(sig.Y1, sig.Z)
            and pairing(sig.Y1, G2(1)) == pairing(G1(1), sig.Y2))

def spseq_chgrep(M: SPSEQ_Msg, sig: SPSEQ_Sig, mu: Scalar) -> tuple[SPSEQ_Msg, SPSEQ_Sig]:
    psi = secret('psi')
    return [M_i*mu for M_i in M], SPSEQ_Sig(Z=sig.Z*(psi*mu), Y1=sig.Y1*(1/psi), Y2=sig.Y2*(1/psi))
