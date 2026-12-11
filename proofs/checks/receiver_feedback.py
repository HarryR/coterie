# "Receiver acceptance with feedback" (paper/README.md#receiver-feedback).
# Run from the repository root:  make checks
#
# The proof rests on one identity and one case split. Both are computed here on the symbolic
# curve, where equality is equality of polynomials in every secret. The coupling and the sum
# over positions are argued in the paper, not computed.
#   1. For ANY ciphertext of the right shape, not only an output of Enc, the point a member
#      trial-decrypts is D * E^r, with D and E functions of the issuer's secrets and the
#      ciphertext alone, r the scalar of that member's key.
#   2. For an output of Enc, E is the identity exactly when the member is in the target.
import itertools
from coterie.construction import scheme
from coterie.construction.policy import encode, key_vector
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import params
from coterie.hazmat.zipe import Ciphertext, e, lift, neg, scale, total2


def factors(pp, msk, y, ct):
    """D and E of the proof, from msk and the ciphertext. No member key is used."""
    cv = pp.curve
    v = msk.v
    Lv = [sum(y_i*(w[row][0]*v[0] + w[row][1]*v[1]) for y_i, w in zip(y, msk.omega)) for row in (0, 1)]
    C_y = total2(scale(C_i, y_i) for C_i, y_i in zip(ct.C, y))
    D = e(pp, lift(cv.G1, msk.k), ct.C0)
    E = e(pp, lift(cv.G1, (Lv[0], Lv[1])), ct.C0) * e(pp, lift(cv.G1, v), neg(C_y))
    return D, E


def arbitrary_ciphertext(pp, n):
    cv = pp.curve
    pair = lambda: (cv.G2*cv.random_scalar('c'), cv.G2*cv.random_scalar('c'))
    return Ciphertext(C0=pair(), C=tuple(pair() for _ in range(n)))


if __name__ == "__main__":
    l = 2
    pp = params(SymbolicCurve(), l)
    cv = pp.curve
    mpk, msk = scheme.issuer_setup(pp)
    ids = list(itertools.product([0, 1], repeat=l))

    arbitrary = 0
    for b in ids:
        y = key_vector(b)
        r = cv.random_scalar('r', nonzero=True)
        sk = zipe.keygen(pp, msk, y, r=r)
        ct = arbitrary_ciphertext(pp, pp.n)
        D, E = factors(pp, msk, y, ct)
        assert zipe.dec(pp, sk, ct) == D * E**r, b
        assert not E.is_identity()              # a generic ciphertext depends on r
        arbitrary += 1
    print("trial point is D * E^r on arbitrary ciphertexts:", arbitrary, "keys")

    encoded = 0
    for sender in ids:
        for j in range(l + 1):
            x = encode(sender, j)
            ct, K = zipe.enc(pp, mpk, x)
            for b in ids:
                y = key_vector(b)
                D, E = factors(pp, msk, y, ct)
                inside = all(sender[i] == b[i] for i in range(j))
                assert E.is_identity() == inside, (sender, j, b)
                assert D == K, (sender, j, b)   # so a member inside reads K whatever r is
                encoded += 1
    print("E is the identity exactly inside the target, and D = K:", encoded, "cases")
    print("ok")
