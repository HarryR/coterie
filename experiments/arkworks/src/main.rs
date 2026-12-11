//! Prints `name=hex` lines: what arkworks itself returns for the generators, a few scalar
//! multiples and their pairings, on BN254 and BLS12-381, in its compressed serialisation.
//! `compare.py`, beside this crate, compares these with the coterie package. This is an
//! interoperability check, not an implementation. Run with `make experiments-arkworks`.
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup};
use ark_serialize::CanonicalSerialize;

fn hex(value: &impl CanonicalSerialize) -> String {
    let mut bytes = Vec::new();
    value.serialize_compressed(&mut bytes).expect("serialise");
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The scalars each point is multiplied by. 1 gives the generators themselves; there are enough
/// of the others that both values of the sign flag occur in each group on each curve
/// (`compare.py` asserts that).
const SCALARS: [(u64, u64); 12] = [
    (1, 1), (2, 3), (5, 7), (1234567, 7654321), (3, 2), (4, 5), (6, 11), (9, 13),
    (10, 17), (12, 19), (14, 23), (15, 29),
];

fn dump<E: Pairing>(curve: &str)
where
    E::ScalarField: From<u64>,
{
    let g1 = E::G1Affine::generator();
    let g2 = E::G2Affine::generator();
    for (a, b) in SCALARS {
        let p = (g1 * E::ScalarField::from(a)).into_affine();
        let q = (g2 * E::ScalarField::from(b)).into_affine();
        println!("{curve}.g1.{a}={}", hex(&p));
        println!("{curve}.g2.{b}={}", hex(&q));
        println!("{curve}.gt.{a}.{b}={}", hex(&E::pairing(p, q).0));
    }
    // scalars as arkworks serialises them, including the largest one
    for k in [0u64, 1, 2, 255, 256, 1234567] {
        println!("{curve}.fr.{k}={}", hex(&E::ScalarField::from(k)));
    }
    println!("{curve}.fr.-1={}", hex(&-E::ScalarField::from(1u64)));
    println!("{curve}.g1.0={}", hex(&E::G1Affine::zero()));
    println!("{curve}.g2.0={}", hex(&E::G2Affine::zero()));
}

fn main() {
    dump::<ark_bn254::Bn254>("bn254");
    dump::<ark_bls12_381::Bls12_381>("bls12-381");
}
