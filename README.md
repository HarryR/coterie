# Coterie

Coterie is a broadcast key-encapsulation scheme for members of a binary tree. Each member holds a credential for one leaf and can send to any subtree containing that leaf. For example, member `01` can address prefix `0`, so members `00` and `01` derive the same key. Sending to prefix `1` requires a credential in the other subtree.

The sender encodes the prefix so that an inner product counts mismatched bits. A zero count selects a recipient. A Fiat–Shamir proof binds the hidden prefix to the sender’s credential while concealing which eligible member sent the broadcast. Recipients verify against their own issuer’s public key. They can receive directly, through a forwarding relay, or through an arbitrator that verifies certified broadcasts before forwarding them. The issuer can read broadcasts under its own key.

[The paper](paper/README.md) gives the algorithms, security games, proofs, and wire formats. The Python package is a research implementation. Its operations are variable-time, and neither the implementation nor the proofs have undergone external review. Each [release](https://github.com/HarryR/coterie/releases) has the paper as a PDF and the package as a wheel.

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

## Who bound it, how far it went, where it came from

Being able to read a delivery tells a member two things: someone under its issuer sent it, and it was addressed to a group the member is in. It does not say how wide that group is or where the sender sits. A note from a teammate to the team looks exactly like a note from anyone to everyone. Two optional features let a sender say more, and each is a proof, not a claim.

**The tag.** A sender gets the key first, encrypts its message with it, and then finishes the broadcast over that encrypted message. A recipient who passes the same bytes back in accepts only if the originator of the broadcast bound exactly those bytes. Other recipients hold the same key, but none of them can attach different bytes to it. The tag is not part of the delivery: the application carries it alongside, to recipients and to any relay that checks.

**Gauges.** Short proofs the sender attaches to show how far the broadcast reaches or where in the tree it comes from. A level is a group seen from the recipient: level 0 is everyone under the issuer, and level `l` is one member.

The package encapsulates a key and does not encrypt. In the example, `aead_encrypt(key, data)` and `aead_decrypt(key, sealed)` stand for the application's own authenticated encryption, for instance AES-GCM or ChaCha20-Poly1305 from a library. The envelope puts a two-byte length before the gauges so that a recipient can split them from the message.

```python
# Sender. Alice is 0101; depth 2 addresses prefix 01. The key exists before anything is sent.
sending = alice.begin(depth=2)
gauges = sending.no_wider_than(1) + sending.origin(1)
envelope = len(gauges).to_bytes(2, "little") + gauges + b"hello team"
sealed = aead_encrypt(sending.key, envelope)
delivery = sending.finish(tag=sealed)             # the proof now covers `sealed`; once only

# Recipient. None unless the delivery is for Bob and its originator bound exactly `sealed`.
opened = bob.open(delivery, tag=sealed)
if opened is not None:
    envelope = aead_decrypt(opened.key, sealed)
    size = int.from_bytes(envelope[:2], "little")
    gauges, message = envelope[2:2 + size], envelope[2 + size:]
    shown = opened.shown(gauges)                  # the verified statements, or None if any fails
    if shown is None:
        print("unknown reach and origin:", message)
    else:
        for gauge in shown:
            print(gauge.kind, gauge.level, gauge.bits)    # no wider than 1 None / origin 1 (0,)
        print(message)
```

| The sender attaches | A recipient learns | What it costs the sender | Bytes |
|---|---|---|---|
| Nothing | Someone under my issuer sent this, and I can read it | Nothing | 0 |
| `finish(tag=...)` | The broadcast's originator bound these exact bytes | Recipients can show that to others | 0 in the delivery; the tag travels beside it |
| `no_wider_than(k)` | The audience, and so the sender, is inside my level-`k` group | Anonymity outside that group | 67 |
| `at_least_as_wide_as(k)` | My whole level-`k` group can read this | Nothing about itself | 67 |
| `exact_reach()` | The exact audience | Anonymity outside the audience | 134 at an interior depth, 67 at the root or a leaf, 0 when `l = 0` |
| `origin(k)` | The first `k` bits of the sender's leaf, whatever the reach | Anonymity outside that prefix | 35 + ⌈k/8⌉ |

Things to keep in mind when building on this:

- **No gauge means unknown.** Show such a message as having an unknown reach. Do not file it under a team because the reader happens to be in that team.
- **The sender chooses how much to show.** It can prove less than the truth, which keeps it anonymous among more people. It cannot prove more: a false gauge is refused when it is made and would not verify.
- **Check before you display.** `shown` returns the verified statements or `None`. Display a reach or an origin only from what it returns, never from anything the message says about itself.
- **Read gauges from the sealed message.** A gauge that verifies is true of the broadcast wherever its bytes came from. That the originator chose to show it with this message follows when the bytes come out of the message given as the tag.
- **The tag binds bytes, not a person.** It shows that whoever made the broadcast bound those bytes. It does not name them, and it says nothing about who wrote the plaintext before it reached them. The same pair can be replayed.
- **Who else can see a gauge.** Inside the encrypted message it is hidden from outsiders and relays, but not from the issuer, which can recover the key of every broadcast under its public key. The length of the envelope, and so which gauges it may hold, is visible to anyone who sees it: pad if that matters. A recipient can pass a gauge on to someone else as evidence.
- **A relay that checks broadcasts needs the tag too:** `verifier.check_and_strip(broadcast, tag=sealed)`.

The paper sets this out in [Gauges: showing reach and origin](paper/README.md#gauges) and proves it in [Binding a message to an honest broadcast](paper/README.md#message-binding) and [What a gauge proves and what it reveals](paper/README.md#gauge-security).

## Implementation

- [Roles](coterie/roles.py) are what an application holds: an issuer, an arbitrator, a membership, a keyring. Each exists only after the check it depends on has passed.
- [Suite](coterie/suite.py) defines the BN254 and BLS12-381 wire formats, validates incoming fields, and exposes the send and receive operations. [Stored vectors](tests/vectors/) give, for each curve, an end-to-end example, one with the blinder given, and tagged broadcasts to every depth with their gauges.
- [Construction](coterie/construction/) implements the subtree policy, sender proof, and algorithms from the paper. The [underlying primitives](coterie/hazmat/) include the pairing backends, zero-inner-product encryption, certificates, and proof algebra.
- [Policy experiments](experiments/) extend the subtree rule with clearance and channel requirements. Their verifiers read the witness in the clear to check authorization and key recovery. The subtree scheme uses the Fiat–Shamir proof.
- [EasyCrypt proofs](proofs/) give the checked lemmas and the assumptions used in the paper’s reductions. The [computed checks](proofs/checks/) are scripts that back the remaining algebra, and the [proofs README](proofs/README.md#what-backs-each-claim) lists, claim by claim, what is machine-checked, computed, or argued only.

## Build

Run `git submodule update --init` once in a fresh clone, then `make proofs` to check all EasyCrypt theories in the pinned Docker container.

With `sympy`, `py_ecc` and `numpy` installed, `make test PYTHON=python` runs the test suite on the symbolic curve and both real curves, and `make checks PYTHON=python` runs the computed checks. The tests take about ten minutes and the checks about two.

Run `make pdf` with Pandoc and pdfLaTeX installed to produce `paper/README.pdf`. The main text uses two columns where marked in the source. The references and appendices use the full page width. The [build workflow](.github/workflows/build.yml) lists the Ubuntu packages for the paper.

To build the Python wheel in `dist/`, run these commands in the active virtual environment.

```sh
python -m pip install 'setuptools>=61' wheel
make wheel PYTHON=python
```

Every push builds both artifacts. Pushing a numeric version tag such as `v0.4.0` also attaches the PDF and wheel to a GitHub Release. The wheel takes its version from [the package](coterie/__init__.py).

## License

Coterie is released under the [MIT license](LICENSE).
