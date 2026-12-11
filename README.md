# Coterie

Coterie is a broadcast key-encapsulation scheme for members of a binary tree. Each member holds a credential for one leaf and can send to any subtree containing that leaf. For example, member `01` can address prefix `0`, so members `00` and `01` derive the same key. Sending to prefix `1` requires a credential in the other subtree.

The sender encodes the prefix so that an inner product counts mismatched bits. A zero count selects a recipient. A Fiat–Shamir proof binds the hidden prefix to the sender’s credential while concealing which eligible member sent the broadcast. Recipients verify against their own issuer’s public key. They can receive directly, through a forwarding relay, or through an arbitrator that verifies certified broadcasts before forwarding them. The issuer can read broadcasts under its own key.

The paper gives the algorithms, security games, proofs, and wire formats. The Python package is a research implementation. Its operations are variable-time, and neither the implementation nor the proofs have undergone external review. [Read the paper](paper/README.md) · [Download a release PDF or wheel](https://github.com/HarryR/coterie/releases)

## Try a broadcast

From the repository root, install the BLS12-381 backend in a Python 3.11 or newer virtual environment.

```sh
python -m pip install -e '.[bls12-381]'
```

An issuer gives each member a credential for one leaf. The member accepts it once, against the issuer public key it trusts and the leaf it expects. From then on a member sends to a prefix of its own leaf and tries what it receives.

```python
import coterie

suite = coterie.bls12_381(l=4)

# Issuer
issuer = suite.create_issuer()
alice_credential = issuer.issue(leaf=(0, 1, 0, 1))
bob_credential = issuer.issue(leaf=(0, 1, 1, 0))

# Members: raises if the credential is malformed, from another issuer, or for another leaf
alice = suite.accept_membership(issuer.public_key, alice_credential, expected_leaf=(0, 1, 0, 1))
bob = suite.accept_membership(issuer.public_key, bob_credential, expected_leaf=(0, 1, 1, 0))

# Alice is 0101. At depth 2 she addresses prefix 01, and Bob, 0110, derives the same key.
delivery, alice_key = alice.send(depth=2)
assert bob.receive(delivery) == alice_key

# At depth 3 she addresses 010. Bob is outside that subtree.
narrower, _ = alice.send(depth=3)
assert bob.receive(narrower) is None
```

Alice supplies no recipient list and Bob guesses no prefix. A delivery for someone else returns `None`; that is the routine case.

To send through an arbitrator that checks broadcasts, a member checks the arbitrator's certificate on its issuer's key once. The checking side needs only the arbitrator's public key.

```python
arbitrator = suite.create_arbitrator()
certificate = arbitrator.certify(issuer.public_key)

certified_alice = alice.for_arbitrator(arbitrator.public_key, certificate)    # checked once
broadcast, alice_key = certified_alice.send(depth=2)

verifier = suite.arbitrator_verifier(arbitrator.public_key)
delivery = verifier.check_and_strip(broadcast)          # None if the broadcast fails the check
assert bob.receive(delivery) == alice_key               # the same receive call
```

An application that holds several memberships can try them together. A delivery names no issuer, so a miss costs one trial per credential held; the keyring shares the decoding.

```python
keyring = suite.keyring()
keyring.add("research", alice)
keyring.add("engineering", bob)

match = keyring.receive_first(delivery)
if match is not None:
    print(match.label, match.key.hex())     # which local membership accepted, and the key
```

`delivery` is the byte string sent to members. The application receives a 32-byte key and chooses how to use it. A broadcast carries no payload.

## Implementation

- [Roles](coterie/roles.py) are what an application holds: an issuer, an arbitrator, a membership, a keyring. Each exists only after the check it depends on has passed.
- [Suite](coterie/suite.py) defines the BN254 and BLS12-381 wire formats, validates incoming fields, and exposes the send and receive operations. [Stored vectors](tests/vectors/) give an end-to-end example for each curve.
- [Construction](coterie/construction/) implements the subtree policy, sender proof, and algorithms from the paper. The [underlying primitives](coterie/hazmat/) include the pairing backends, zero-inner-product encryption, certificates, and proof algebra.
- [Policy experiments](experiments/) extend the subtree rule with clearance and channel requirements. Their verifiers read the witness in the clear to check authorization and key recovery. The subtree scheme uses the Fiat–Shamir proof.

## Build

Run `make pdf` with Pandoc and pdfLaTeX installed to produce `paper/README.pdf`. The main text uses two columns where marked in the source. The references and appendices use the full page width. The [build workflow](.github/workflows/build.yml) lists the Ubuntu packages for the paper.

To build the Python wheel in `dist/`, run these commands in the active virtual environment.

```sh
python -m pip install 'setuptools>=61' wheel
make wheel PYTHON=python
```

Every push builds both artifacts. Pushing a numeric version tag such as `v0.3.0` also attaches the PDF and wheel to a GitHub Release. The wheel takes its version from [the package](coterie/__init__.py).

[MIT license](LICENSE)
