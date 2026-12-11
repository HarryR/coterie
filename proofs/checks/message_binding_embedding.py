# The embedding in the reduction of "Binding a message to an honest broadcast"
# (paper/README.md#message-binding).
# Run from the repository root:  make checks
#
# The claim: nobody but its sender can make a verifier accept an honest broadcast's
# statement with a different tag. The argument: a different message is a different hash
# input, so two accepting transcripts at it give a witness, and relation (a), C_0 = [s]A',
# makes that witness contain the encryption scalar s. So a forger yields s, a discrete log in G2.
#
# For that to be a reduction, the honest broadcast has to be producible from S = [s]G2 ALONE,
# by someone who ran Setup (so knows a, u, omega, k) but does not know s. Computed here, on the
# symbolic curve where equality is equality in every secret:
#   1. rho can be chosen first and H_rho programmed, because K is computable from S and rho
#   2. the blinded key [rho]mpk, the ciphertext for any x, and K come out exactly as an honest
#      sender's with z = s*rho
# The sender's other fields and the proof are simulated without s as in the existing proofs.
# proofs/Blinder.ec proves this coupling in EasyCrypt for an abstract list of coefficients, and
# proofs/MessageBinding.ec the extraction algebra. This script ties them to the package: the real
# public key and ciphertext have the form those theories assume. The fork is not computed here.
from coterie.construction.policy import encode
from coterie.hazmat import zipe
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import params
from coterie.hazmat.zipe import MPK, inner, lift, _mat, _mat_T_vec, _vec

l = 3
pp = params(SymbolicCurve(), l)
cv, n = pp.curve, pp.n

# Setup, keeping its coins
a, v, k = _vec(pp, 'a'), _vec(pp, 'v'), _vec(pp, 'k')
u = _mat(pp, 'u')
omega = tuple(_mat(pp, 'w') for _ in range(n))
ua = _mat_T_vec(u, a)
wa = [_mat_T_vec(w_i, a) for w_i in omega]
mpk = MPK(A=lift(cv.G2, a), U=lift(cv.G2, ua), W=tuple(lift(cv.G2, w) for w in wa), T=cv.G2*inner(k, a))

s = cv.random_scalar('s', nonzero=True)
S = cv.G2*s                                     # all the reduction is given
rho = cv.random_scalar('rho', nonzero=True)     # chosen by the reduction, then programmed

cases = 0
for sender in [(0, 0, 0), (1, 0, 1), (1, 1, 1)]:
    for depth in range(l + 1):
        x = encode(sender, depth)
        # the honest sender: z = s*rho, K = e(G1, T)^z, mpk' = [rho]mpk, ct = Enc(mpk', x; s)
        K = zipe.derived_point(pp, mpk, s*rho)
        blinded = mpk.scaled(rho)
        ct = zipe.ciphertext(blinded, x, s)
        # the reduction: scalars it knows, times S
        K_sim = cv.pairing(cv.G1, S*(rho*inner(k, a)))
        C0_sim = (S*(rho*a[0]), S*(rho*a[1]))
        C_sim = tuple((S*(rho*(x_i*ua[0] + w[0])), S*(rho*(x_i*ua[1] + w[1]))) for x_i, w in zip(x, wa))
        assert K_sim == K and C0_sim == ct.C0 and C_sim == ct.C, (sender, depth)
        cases += 1
print(f"an honest broadcast's K, [rho]mpk and ciphertext are computable from [s]G2 without s: {cases} cases")
print("ok")
