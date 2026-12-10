# paper/DRAFTv2.md section 2.5: the two hashes.
#
# The scheme is a key encapsulation: a broadcast carries no payload, and what a recipient gets
# is a key. There is no AEAD. What a recipient encrypts under the key is the application's
# business.
from __future__ import annotations
import hashlib
from typing import TYPE_CHECKING
from .curve import FieldElement, GTPoint

if TYPE_CHECKING:
    from .params import Params


def h_rho(pp: Params, K: GTPoint) -> FieldElement:
    """H_rho : G_T -> Z_q^x, a random oracle. rho is not chosen, it is a hash of the derived
    point: whoever can decrypt can recompute it, nobody else can, and it never travels."""
    return pp.curve.hash_to_scalar(b"coterie/H_rho", K)


def kdf(pp: Params, K: GTPoint) -> bytes:
    """KDF(K) -> key, the key a broadcast encapsulates. The derived point K is never used
    directly: a candidate for it can be checked against the wire (5.8)."""
    return hashlib.sha256(b"coterie/KDF" + pp.curve.encode(K)).digest()
