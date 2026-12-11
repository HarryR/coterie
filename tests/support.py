# Shared by the tests: public parameters on the symbolic curve, and one small deployment.
import itertools
from coterie.construction import scheme
from coterie.hazmat.curve.symbolic import SymbolicCurve
from coterie.hazmat.params import Params, params
from coterie.construction.policy import Id, Mask


def symbolic_params(l: int) -> Params:
    return params(SymbolicCurve(), l)


class Group:
    """One arbitrator, one certified issuer with a key for every id, one uncertified issuer."""
    def __init__(self, pp: Params) -> None:
        self.pp = pp
        self.l = pp.l
        self.ask, self.apk = scheme.arb_setup(pp)
        self.mpk, self.msk = scheme.issuer_setup(pp)
        self.sigma = scheme.certify(pp, self.ask, self.mpk)
        self.mpk_z, self.msk_z = scheme.issuer_setup(pp)
        self.members: list[Id] = list(itertools.product([0, 1], repeat=pp.l))
        self.masks: list[Mask] = list(itertools.product([True, False], repeat=pp.l))
        self.keys = {b: scheme.issue(pp, self.msk, b) for b in self.members}
