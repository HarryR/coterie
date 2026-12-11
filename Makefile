.PHONY: pdf clean test test-symbolic test-bn254 test-bls12-381 vectors typecheck checks checks-slow wheel \
	rust-toolchain experiments-arkworks clean-rust

# ---- the write-up: paper/README.md, built by paper/Makefile ----
pdf:
	$(MAKE) -C paper pdf

.PHONY: proofs
proofs:
	$(MAKE) -C proofs check

# ---- the coterie package: the model of the write-up ----
# the project venv has everything: sympy (symbolic curve), py_ecc (bn254), numpy (the
# generic-group checks) and setuptools (the wheel)
PYTHON ?= ../.venv/bin/python
PYREFLY ?= ../.venv/bin/pyrefly
# scripts that back individual claims of the paper; each asserts and exits non-zero on failure.
# proofs/checks/ holds the computed checks of the security arguments (proofs/README.md says which
# claim each backs). review/ and reference/ are not committed, so a fresh clone skips them.
# experiments/ is on the path for the scripts that import testability, and old/ for
# reference/ka1779.py, which uses the first design's modules
CHECKS = experiments/clearance.py experiments/dual.py experiments/gt_encoding.py \
	$(sort $(wildcard proofs/checks/*.py)) \
	$(sort $(wildcard review/*.py)) $(sort $(wildcard reference/*.py))
# several minutes each
SLOW_CHECKS = experiments/testability.py experiments/g1broadcast.py

# everything: the exhaustive tests on the symbolic curve, and a smoke suite on each real curve
test:
	$(PYTHON) -m unittest discover --start-directory tests --top-level-directory .

test-symbolic:
	$(PYTHON) -m unittest tests.test_zipe tests.test_sig tests.test_scheme

test-bn254:
	$(PYTHON) -m unittest tests.test_bn254

test-bls12-381:
	$(PYTHON) -m unittest tests.test_bls12_381

# regenerate the stored sender-to-recipient vectors (tests/vectors/). Only when an encoding
# or the sampling is meant to change: the tests compare against the stored files
vectors:
	$(PYTHON) -m tests.make_vectors

typecheck:
	$(PYREFLY) check

checks:
	@set -e; for f in $(CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments:old $(PYTHON) $$f; done

checks-slow:
	@set -e; for f in $(SLOW_CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments $(PYTHON) $$f; done

# setuptools' own directories under build/ are removed first: it would otherwise ship modules
# left there by an earlier layout. build/rust/ is not touched
wheel:
	$(RM) -r build/lib build/bdist.* dist
	$(PYTHON) -m pip wheel . --no-deps --no-build-isolation --wheel-dir dist

# ---- Rust, in the official container ----
# Nothing is installed on the host. The repository is bind-mounted at /work and the container
# runs as the calling user, so whatever it writes belongs to them. No volumes: cargo's and
# rustup's directories are bind mounts under build/rust/, so the toolchain, the crate downloads
# and the compiled dependencies persist across runs. `make clean` leaves them; `make clean-rust`
# removes them.
#
# The image supplies rustup and a C linker. The toolchain itself is the one pinned in the
# crate's rust-toolchain.toml, installed by rustup into build/rust/rustup on first use.
#
# The only Rust here today is an interoperability check (experiments/arkworks/). RUST_WORKDIR
# is the directory a command runs in, relative to the repository.
DOCKER ?= docker
RUST_IMAGE ?= rust:slim
RUST_CACHE = $(CURDIR)/build/rust
RUST_DIRS = $(RUST_CACHE)/cargo $(RUST_CACHE)/rustup $(RUST_CACHE)/target
RUST_DOCKER = $(DOCKER) run --rm --init \
	--user $(shell id -u):$(shell id -g) \
	--mount type=bind,source=$(CURDIR),target=/work \
	--mount type=bind,source=$(RUST_CACHE)/cargo,target=/cargo \
	--mount type=bind,source=$(RUST_CACHE)/rustup,target=/rustup \
	--env CARGO_HOME=/cargo --env RUSTUP_HOME=/rustup --env HOME=/cargo \
	--env CARGO_TARGET_DIR=/work/build/rust/target \
	--env PATH=/cargo/bin:/usr/local/cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
	--workdir /work/$(RUST_WORKDIR)
RUST_WORKDIR ?= experiments/arkworks
RUST = $(RUST_DOCKER) $(RUST_IMAGE)

$(RUST_DIRS):
	mkdir -p $@

# installs the pinned toolchain into build/rust/rustup; a no-op once it is there
rust-toolchain: | $(RUST_DIRS)
	$(RUST) sh -c 'rustup which rustc >/dev/null 2>&1 || rustup toolchain install --no-self-update'

# arkworks' own encodings of the generators, a pairing and a few multiples, on both curves,
# compared with the package's (experiments/arkworks/compare.py)
experiments-arkworks: rust-toolchain
	$(RUST) cargo run --release --locked --quiet > build/rust/arkworks.txt
	PYTHONPATH=. $(PYTHON) experiments/arkworks/compare.py build/rust/arkworks.txt

clean-rust:
	$(RM) -r build/rust

clean:
	$(MAKE) -C paper clean
	$(RM) -r dist build/lib build/bdist.* coterie.egg-info
