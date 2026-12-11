# Test vectors: one seeded deployment per suite, as hex, in two tiers.
#
# Tier 2 (coterie-v0-<curve>-subtree-l2.json) is end to end, sender to recipient. Another
# implementation's acceptance criterion is that `receive` on the recipient's key and the
# delivery gives `key`, that the outsider gets nothing, and that the arbitrator accepts the
# broadcast. It depends on the encoding of G_T, through rho = H_rho(K).
#
# Tier 1 (...-tier1.json) is the same deployment with the blinder rho GIVEN, so nothing in it
# depends on G_T. It carries the proof's witness, which opens every field of the broadcast: an
# implementation can check [rho]mpk, the ciphertext for (x, s), the blinded key, the proof and
# both verifiers' checks before its target-group encoding agrees with ours.
#
# Everything random is drawn from the seed, so the files can be regenerated exactly; another
# implementation does not need the seed.
#
# Write the files:  ../.venv/bin/python -m tests.make_vectors      (from sketch/)
import hashlib
import json
from pathlib import Path
from typing import Callable
from coterie import suite as suites
from coterie.construction import scheme
from coterie.construction.policy import encode
from coterie.construction.proof import SUBTREE
from coterie.hazmat.curve import FieldElement
from coterie.suite import Suite

SEED = b"coterie test vector 1"
L = 2
SUITES: dict[str, Callable[[int, bytes | None], Suite]] = {"bn254": suites.bn254, "bls12-381": suites.bls12_381}

def path(curve: str) -> Path:
    return Path(__file__).parent / "vectors" / f"coterie-v0-{curve}-subtree-l{L}.json"

def build(curve: str) -> dict[str, str]:
    """Members 00, 01 and 10 of one issuer; 01 broadcasts to its depth-1 subtree, 0*."""
    su = SUITES[curve](L, SEED)
    pp = su.pp
    ask, apk = scheme.arb_setup(pp)
    mpk, msk = scheme.issuer_setup(pp)
    sigma = scheme.certify(pp, ask, mpk)
    keys = {b: scheme.issue(pp, msk, b) for b in [(0, 0), (0, 1), (1, 0)]}
    certified = su.accept_certificate(apk, mpk, su.encode_certificate(sigma))
    broadcast, key = su.send_certified(certified, keys[(0, 1)], 1)
    return {
        "suite": su.name,
        "seed": SEED.decode(),
        "commitment_base": su.curve.encode(pp.H).hex(),
        "arbitrator_key": su.encode_arbitrator_key(apk).hex(),
        "issuer_public_key": su.encode_public_key(mpk).hex(),
        "certificate": su.encode_certificate(sigma).hex(),
        "sender": "01",
        "depth": "1",
        "recipient": "00",
        "recipient_key": su.encode_member_key(keys[(0, 0)]).hex(),
        "outsider": "10",
        "outsider_key": su.encode_member_key(keys[(1, 0)]).hex(),
        "broadcast": broadcast.hex(),
        "delivery": su.strip(broadcast).hex(),
        "key": key.hex(),
    }

def path_tier1(curve: str) -> Path:
    return Path(__file__).parent / "vectors" / f"coterie-v0-{curve}-subtree-l{L}-tier1.json"

def tier1_rho(su: Suite) -> FieldElement:
    """The given blinder: a fixed nonzero scalar, derived from a label so that it is not special."""
    q = su.curve.Fr.q       # type: ignore[attr-defined]
    n = int.from_bytes(hashlib.sha512(b"coterie tier 1 rho").digest(), 'little') % (q - 1) + 1
    return su.curve.decode_scalar(n.to_bytes(su.curve.SCALAR_BYTES, 'little'))

def build_tier1(curve: str) -> dict[str, str]:
    """The deployment of `build`, with member 01 broadcasting to 0* under a given rho."""
    su = SUITES[curve](L, SEED)
    pp, enc = su.pp, su.curve.encode
    ask, apk = scheme.arb_setup(pp)
    mpk, msk = scheme.issuer_setup(pp)
    sigma = scheme.certify(pp, ask, mpk)
    keys = {b: scheme.issue(pp, msk, b) for b in [(0, 0), (0, 1), (1, 0)]}
    rho = tier1_rho(su)
    draft = scheme.prepare(pp, mpk, sigma, keys[(0, 1)], encode((0, 1), 1), rho=rho)
    beta = draft.broadcast(SUBTREE.prove(pp, draft.stmt, draft.witness))
    assert beta.sigma is not None
    w = draft.witness
    broadcast = su.encode_broadcast(beta)
    scalars = lambda *values: b"".join(enc(v) for v in values).hex()
    return {
        "suite": su.name,
        "tier": "1",
        "seed": SEED.decode(),
        "commitment_base": enc(pp.H).hex(),
        "arbitrator_key": su.encode_arbitrator_key(apk).hex(),
        "issuer_public_key": su.encode_public_key(mpk).hex(),
        "certificate": su.encode_certificate(sigma).hex(),
        "sender": "01",
        "sender_key": su.encode_member_key(keys[(0, 1)]).hex(),
        "depth": "1",
        "rho": scalars(rho),
        "witness_s": scalars(w.s),
        "witness_mu": scalars(*w.mu[0]),
        "witness_t": scalars(*w.t),
        "witness_f": scalars(*w.f),
        "witness_g": scalars(*w.g),
        "blinded_public_key": su.encode_public_key(beta.mpk).hex(),
        "adapted_certificate": su.encode_certificate(beta.sigma).hex(),
        "broadcast": broadcast.hex(),
        "delivery": su.strip(broadcast).hex(),
    }

if __name__ == "__main__":
    for curve in SUITES:
        path(curve).write_text(json.dumps(build(curve), indent=2) + "\n")
        print("wrote", path(curve))
        path_tier1(curve).write_text(json.dumps(build_tier1(curve), indent=2) + "\n")
        print("wrote", path_tier1(curve))
