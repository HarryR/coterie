# paper/README.md section 2.5: the two hashes.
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


def derive(pp: Params, K: GTPoint) -> tuple[FieldElement, bytes]:
    """(H_rho(K), KDF(K)), encoding K once. Encoding a G_T element is the expensive part on a
    real curve (section 8), and both hashes take the same bytes under different tags."""
    data = pp.curve.encode(K)
    return _h_rho(pp, data), _kdf(pp, data)


def h_rho(pp: Params, K: GTPoint) -> FieldElement:
    """H_rho : G_T -> Z_q^x, a random oracle. rho is not chosen, it is a hash of the derived
    point: whoever can decrypt can recompute it, nobody else can, and it never travels."""
    return _h_rho(pp, pp.curve.encode(K))


def kdf(pp: Params, K: GTPoint) -> bytes:
    """KDF(K) -> key, the key a broadcast encapsulates. The derived point K is never used
    directly: a candidate for it can be checked against the wire (5.8)."""
    return _kdf(pp, pp.curve.encode(K))


def _h_rho(pp: Params, encoded_K: bytes) -> FieldElement:
    return pp.curve.hash_to_scalar(pp.label(b"H_rho"), encoded_K)


def _kdf(pp: Params, encoded_K: bytes) -> bytes:
    return hashlib.sha256(pp.label(b"KDF") + b"\x00" + encoded_K).digest()
