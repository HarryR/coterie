.PHONY: pdf two-column clean test test-symbolic test-bn254 typecheck checks checks-slow wheel

# ---- the write-up: paper/DRAFTv2.md, built by paper/Makefile ----
pdf two-column:
	$(MAKE) -C paper $@

# ---- the coterie package: the model of the write-up ----
# the project venv has everything: sympy (symbolic curve), py_ecc (bn254), numpy (the
# generic-group checks) and setuptools (the wheel)
PYTHON ?= ../.venv/bin/python
PYREFLY ?= ../.venv/bin/pyrefly
# scripts that back individual claims of the draft; each asserts and exits non-zero on failure.
# review/ and reference/ are not committed, so in a fresh clone only the experiments run.
# experiments/ is on the path for the scripts that import testability, and old/ for
# reference/ka1779.py, which uses the first design's modules
CHECKS = experiments/clearance.py experiments/dual.py experiments/gt_encoding.py \
	$(sort $(wildcard review/*.py)) $(sort $(wildcard reference/*.py))
# several minutes each
SLOW_CHECKS = experiments/testability.py experiments/g1broadcast.py

# everything: the exhaustive tests on the symbolic curve, and the smoke suite on BN254
test:
	$(PYTHON) -m unittest discover --start-directory tests --top-level-directory .

test-symbolic:
	$(PYTHON) -m unittest tests.test_zipe tests.test_sig tests.test_scheme

test-bn254:
	$(PYTHON) -m unittest tests.test_bn254

typecheck:
	$(PYREFLY) check

checks:
	@set -e; for f in $(CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments:old $(PYTHON) $$f; done

checks-slow:
	@set -e; for f in $(SLOW_CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments $(PYTHON) $$f; done

# build/ is removed first: setuptools would otherwise ship modules left there by an earlier layout
wheel:
	$(RM) -r build dist
	$(PYTHON) -m pip wheel . --no-deps --no-build-isolation --wheel-dir dist

clean:
	$(MAKE) -C paper clean
	$(RM) -r dist build coterie.egg-info
