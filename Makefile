# Portable Self-Contained Makefile for 3D Translative Polytope Packing Upper Bounds (v1.0.0)
# Supports macOS (clang++) and Linux x86_64/arm64 (g++ or clang++) with ZERO hardcoded paths.

CXX      ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off -pthread
PYTHON   ?= python3
SYM_PY   ?= $(PYTHON)
OBJDUMP  ?= objdump
NM       ?= nm
THREADS  ?= 8
TECTONIC ?= tectonic

SHA256_CMD := $(shell command -v sha256sum >/dev/null 2>&1 && echo "sha256sum" || echo "shasum -a 256")
BODIES     := cuboctahedron octahedron truncated_cube

.PHONY: all headers build audit-fma verify-exact verify-quadrature test-soundness test-neg certify lean paper verify-all verify-release clean

all: build audit-fma

headers:
	@for b in $(BODIES); do \
	  $(PYTHON) -I gen_translative_headers.py certs/cert_$${b}_d15.json certs/cert_$${b}_d15.h || exit 1; \
	done

build:
	@S_SHA=$$($(SHA256_CMD) certify_translative_3d.cpp | awk '{print $$1}'); \
	for b in $(BODIES); do \
	  H_SHA=$$($(SHA256_CMD) certs/cert_$${b}_d15.h | awk '{print $$1}'); \
	  $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"certs/cert_$${b}_d15.h\" \
	    -DCERT_HDR_SHA256=\"$$H_SHA\" -DCERT_SRC_SHA256=\"$$S_SHA\" \
	    certify_translative_3d.cpp -o certify_$${b}_d15 -lm || exit 1; \
	done

audit-fma: build
	$(PYTHON) -I -S -B audit_fma.py --test
	@for b in $(BODIES); do \
	  $(PYTHON) -I -S -B audit_fma.py ./certify_$${b}_d15 $(OBJDUMP) $(NM) || exit 1; \
	done

verify-exact:
	@for b in $(BODIES); do \
	  $(PYTHON) -I verify_exact_translative.py certs/cert_$${b}_d15.json certs/cert_$${b}_d15.h || exit 1; \
	done

verify-quadrature:
	@for b in $(BODIES); do \
	  $(SYM_PY) -I -B verify_quadrature_crosscheck.py certs/cert_$${b}_d15.json || exit 1; \
	done

test-soundness:
	@for b in $(BODIES); do \
	  $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"certs/cert_$${b}_d15.h\" \
	    test_soundness_translative.cpp -o test_soundness_$${b} -lm || exit 1; \
	  ./test_soundness_$${b} || exit 1; \
	done

test-neg:
	CXX=$(CXX) $(PYTHON) -I test_negative_controls.py

certify: verify-exact build audit-fma
	@mkdir -p logs
	@for b in $(BODIES); do \
	  ./certify_$${b}_d15 --threads $(THREADS) --log logs/cert_$${b}_d15.log || exit 1; \
	done
	$(PYTHON) -I verify_cert_logs.py . logs --bin-dir .

lean:
	cd lean && lake --wfail build && $(PYTHON) -I verify_axioms.py && lake env leanchecker --fresh Translative3DV1

paper:
	cd paper && $(TECTONIC) translative_3d_polytopes_v1.tex

verify-all:
	$(PYTHON) -I verify_all.py --sym-python $(SYM_PY) --cxx $(CXX) --threads $(THREADS) --logdir logs

verify-release:
	$(SHA256_CMD) -c SHA256SUMS.txt
	$(MAKE) SYM_PY=$(SYM_PY) CXX=$(CXX) THREADS=$(THREADS) verify-all
	$(MAKE) lean
	$(MAKE) clean

clean:
	rm -f certify_cuboctahedron_d15 certify_octahedron_d15 certify_truncated_cube_d15 \
	      test_soundness_cuboctahedron test_soundness_octahedron test_soundness_truncated_cube
	rm -rf __pycache__ lean/__pycache__
