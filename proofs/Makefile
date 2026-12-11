DOCKER ?= docker
EASYCRYPT_IMAGE ?= ghcr.io/easycrypt/ec-test-box:r2026.03@sha256:5702899e19f0c4dd395a7c5dd04ac7a24be8b5ee03d6809b50d06a7b04f4b3a2

.PHONY: check
check:
	$(DOCKER) run --rm --network none \
		--mount "type=bind,source=$(CURDIR),target=/proofs,readonly" \
		$(EASYCRYPT_IMAGE) sh -ec 'cd "$$(mktemp -d)"; cp /proofs/*.ec .; \
			if grep -nE "(^|[^[:alnum:]_])admit([^[:alnum:]_]|$$)" *.ec; then exit 1; fi; \
			for theory in *.ec; do printf "\ntheory FileEnd. end FileEnd.\n" >> "$$theory"; done; \
			for theory in *.ec; do printf "Checking %s\n" "$$theory"; \
				opam exec -- easycrypt compile -I . -I /proofs/fsec/proof -I /proofs/fsec/deps/rewinding "$$theory"; done'
