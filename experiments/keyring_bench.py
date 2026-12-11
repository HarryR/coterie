# What a keyring saves on a delivery that is for none of its memberships.
# Run from sketch/:  PYTHONPATH=. ../.venv/bin/python experiments/keyring_bench.py [credentials] [id bits]
#
# A delivery names no issuer, so a miss costs one trial decryption per distinct credential. The
# keyring cannot avoid that. What it shares is everything else: the delivery is decoded and
# validated once, and the ciphertext sum is computed once per distinct leaf. This compares a
# loop over `Membership.receive` with `Keyring.receive_first`, on BN254 with py_ecc, where the
# absolute times are those of a pure-Python backend and only the ratio means anything.
import sys
import time
import coterie


def main(n: int, l: int) -> None:
    suite = coterie.bn254(l=l)
    leaf = (0,)*l
    members = []
    for _ in range(n):                                  # the same leaf under n independent issuers
        issuer = suite.create_issuer()
        members.append(suite.accept_membership(issuer.public_key, issuer.issue(leaf), leaf))
    stranger = suite.create_issuer()
    sender = suite.accept_membership(stranger.public_key, stranger.issue(leaf), leaf)
    delivery, _ = sender.send(depth=l)                  # under an issuer nobody here belongs to

    start = time.perf_counter()
    assert all(m.receive(delivery) is None for m in members)
    loop = time.perf_counter() - start

    keyring = suite.keyring()
    for i, m in enumerate(members):
        keyring.add(i, m)
    start = time.perf_counter()
    assert keyring.receive_first(delivery) is None
    ring = time.perf_counter() - start
    assert keyring.trials == n

    print(f"{suite.name}: {n} credentials, the same leaf under {n} issuers, a delivery for none of them")
    print(f"  loop over receive     {loop:6.2f} s   {loop/n*1000:6.0f} ms per credential")
    print(f"  keyring.receive_first {ring:6.2f} s   {ring/n*1000:6.0f} ms per credential   ({keyring.trials} trials)")
    print(f"  ratio {loop/ring:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6, int(sys.argv[2]) if len(sys.argv) > 2 else 4)
