# arkworks itself against the package, on both curves.
#
# The crate in this directory prints what arkworks returns, in its own compressed serialisation, for the
# generators, a few scalar multiples and their pairings. This script computes the same values
# with the package and compares. Run from sketch/:  make experiments-arkworks
#
#   G_T    must be equal on both curves: the canonical encoding of the paper is arkworks'.
#   G_1, G_2 must be equal on both curves. On BLS12-381 that is the standard compressed form.
#          BN254 has no standard one; the suite's canonical form is arkworks' (ark-serialize).
#          The sample has to include both values of the sign flag in each group.
#   Scalars must be equal on both curves: 32 bytes, least significant byte first.
import sys
from coterie.hazmat.curve.bls12_381 import BLS12_381
from coterie.hazmat.curve.bn254 import BN254


def read(path: str) -> dict[str, bytes]:
    out = {}
    for line in open(path):
        name, _, value = line.strip().partition("=")
        if name:
            out[name] = bytes.fromhex(value)
    return out


def compare(name: str, curve, ark: dict[str, bytes]) -> dict[str, list[bool]]:
    result: dict[str, list[bool]] = {"g1": [], "g2": [], "gt": [], "fr": []}
    for key, value in ark.items():
        prefix, kind, *scalars = key.split(".")
        if prefix != name:
            continue
        ints = [int(s) for s in scalars]
        if kind == "fr":
            result[kind].append(curve.encode(ints[0] % curve.Fr.q) == value)        # -1 is q - 1
            continue
        if kind == "g1":
            mine = curve.encode(curve.G1*ints[0])
        elif kind == "g2":
            mine = curve.encode(curve.G2*ints[0])
        else:
            mine = curve.encode(curve.pairing(curve.G1*ints[0], curve.G2*ints[1]))
        result[kind].append(mine == value)
    return result


def sign_flags(name: str, kind: str, ark: dict[str, bytes]) -> set[bool]:
    """Which values of the sign-of-y flag occur. arkworks puts it in the top bit of the last
    byte on BN254; the BLS12-381 standard puts it in bit 5 of the first byte."""
    values = [v for k, v in ark.items() if k.startswith(f"{name}.{kind}.") and not k.endswith(".0")]
    return {bool(v[-1] & 0x80) if name == "bn254" else bool(v[0] & 0x20) for v in values}


if __name__ == "__main__":
    ark = read(sys.argv[1] if len(sys.argv) > 1 else "build/rust/arkworks.txt")
    for name, curve in [("bn254", BN254()), ("bls12-381", BLS12_381())]:
        for kind, same in compare(name, curve, ark).items():
            print(f"{name} {kind}: {sum(same)} of {len(same)} equal to arkworks")
            assert same and all(same), (name, kind)
        for kind in ("g1", "g2"):
            assert sign_flags(name, kind, ark) == {False, True}, (name, kind, "one value of the sign flag is untested")
    print("both values of the sign flag occur in each group on each curve")
    print("BN254 e(G_1, G_2) from arkworks begins", ark["bn254.gt.1.1"][:32].hex())
    print("ok")
