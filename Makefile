.PHONY: pdf two-column clean test typecheck checks checks-slow wheel

# ---- the write-up: paper/DRAFTv2.md, built by paper/Makefile ----
pdf two-column:
	$(MAKE) -C paper $@

# ---- the coterie package: the symbolic model of the write-up ----
# sympy lives in the system python, not the project venv
PYTHON ?= /usr/bin/python3
PYREFLY ?= ../.venv/bin/pyrefly
# scripts that back individual claims of the draft; each asserts and exits non-zero on failure.
# review/ and reference/ are not committed, so in a fresh clone only the experiments run
CHECKS = experiments/clearance.py experiments/dual.py $(sort $(wildcard review/*.py)) $(sort $(wildcard reference/*.py))
# the generic-group checks; several minutes each
SLOW_CHECKS = experiments/testability.py experiments/g1broadcast.py

test:
	$(PYTHON) -m unittest discover --start-directory tests

typecheck:
	$(PYREFLY) check

checks:
	@set -e; for f in $(CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments $(PYTHON) $$f; done

checks-slow:
	@set -e; for f in $(SLOW_CHECKS); do echo "== $$f"; PYTHONPATH=.:experiments $(PYTHON) $$f; done

# built with the system setuptools, so nothing is downloaded
wheel:
	$(PYTHON) -m pip wheel . --no-deps --no-build-isolation --wheel-dir dist

clean:
	$(MAKE) -C paper clean
	$(RM) -r dist build coterie.egg-info
