#!/usr/bin/env python3
"""
Master Verification Orchestrator for 3D Translative Polytope Packing Upper Bounds (v1.0.0).
Runs ALL verification gates end-to-end with ZERO skips:
  1. Exact-Q 7/7 algebraic + canonical ASCII header verification on all 3 bodies
  2. Independent 54^3 (157,464-node) Gauss-Hermite quadrature cross-check on all 3 bodies
  3. Zero-FMA disassembly + nm -u audit self-tests + fresh hash-bound C++17 builds for all 3 bodies
  4. External #include C++17 soundness harnesses for all 3 bodies (gradual_underflow_ok, TM2, coverage)
  5. Live C++17 zero-FMA FE_UPWARD 3D certification replay for all 3 bodies (tree_ok=1)
  6. Adversarial negative-control & mutation suite (including compiled std::fma, octal index, negative sqrt(2), & log metadata controls)
  7. Production proof-log & SHA-256 provenance audit (fail-closed on nonexistent --logdir, with live-replay deterministic parity check)
"""
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run without -O / -OO")

BODIES = ["cuboctahedron", "octahedron", "truncated_cube"]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_step(label, cmd, env=None):
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode != 0:
        raise SystemExit(f"VERIFY_ALL FAIL at [{label}] (exit={r.returncode})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sym-python", default=sys.executable, help="Python with numpy for 54^3 Gauss-Hermite quadrature cross-check")
    ap.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--logdir", default=None, help="Production log directory to audit (fail-closed if nonexistent)")
    ap.add_argument("--skip-neg", action="store_true")
    args = ap.parse_args()

    if args.logdir is not None and not os.path.isdir(args.logdir):
        print(f"ERROR: --logdir '{args.logdir}' does not exist or is not a directory!", file=sys.stderr)
        sys.exit(2)

    base = os.path.dirname(os.path.abspath(__file__))
    py = sys.executable
    env = dict(os.environ)
    env["CXX"] = args.cxx

    # 1. Exact-Q 7/7 verifier on all 3 bodies
    for b in BODIES:
        run_step(f"1. Exact-Q Verifier ({b})", [
            py, "-I", os.path.join(base, "verify_exact_translative.py"),
            os.path.join(base, "certs", f"cert_{b}_d15.json"),
            os.path.join(base, "certs", f"cert_{b}_d15.h"),
        ])

    # 2. Independent 54^3 Gauss-Hermite quadrature cross-check on all 3 bodies
    for b in BODIES:
        run_step(f"2. 54^3 Gauss-Hermite Quadrature Cross-Check ({b})", [
            args.sym_python, "-I", "-B", os.path.join(base, "verify_quadrature_crosscheck.py"),
            os.path.join(base, "certs", f"cert_{b}_d15.json"),
        ])

    # 3. FMA auditor & Lean axiom allowlist verifier self-tests
    run_step("3a. Zero-FMA Disassembly + Symbol-Table Self-Test", [
        py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), "--test",
    ])
    run_step("3b. Lean Axiom Allowlist Verifier Self-Test", [
        py, "-I", "-S", "-B", os.path.join(base, "lean", "verify_axioms.py"), "--test",
    ])

    # 4 & 5. Fresh isolated compile -> FMA audit -> Soundness harness -> Live 3D certification replay
    with tempfile.TemporaryDirectory(prefix="translative_verify_") as td:
        src_cpp = os.path.join(base, "certify_translative_3d.cpp")
        src_sha = sha256_file(src_cpp)
        cxx_flags = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-frounding-math", "-ffp-contract=off", "-pthread", f"-I{base}"]

        for b in BODIES:
            hdr_rel = f"certs/cert_{b}_d15.h"
            hdr_abs = os.path.join(base, hdr_rel)
            hdr_sha = sha256_file(hdr_abs)
            bin_p = os.path.join(td, f"certify_{b}_d15")
            tst_p = os.path.join(td, f"test_soundness_{b}")
            rep_log = os.path.join(td, f"cert_{b}_d15.log")

            run_step(f"4a. Fresh Compile Certifier ({b})", [
                args.cxx, *cxx_flags,
                f'-DCERT_HEADER="{hdr_rel}"',
                f'-DCERT_HDR_SHA256="{hdr_sha}"',
                f'-DCERT_SRC_SHA256="{src_sha}"',
                src_cpp, "-o", bin_p, "-lm",
            ])
            run_step(f"4b. FMA Disassembly + nm -u Audit ({b})", [
                py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), bin_p,
            ])
            run_step(f"4c. Compile External Soundness Harness ({b})", [
                args.cxx, *cxx_flags,
                f'-DCERT_HEADER="{hdr_rel}"',
                os.path.join(base, "test_soundness_translative.cpp"),
                "-o", tst_p, "-lm",
            ])
            run_step(f"4d. Run External Soundness Harness ({b})", [tst_p])
            run_step(f"5. Live 3D FE_UPWARD Certification Replay ({b})", [
                bin_p, "--threads", str(args.threads), "--log", rep_log,
            ])

        run_step("5b. Audit Live Replay Logs (Direct Binary SHA-256 Binding)", [
            py, "-I", os.path.join(base, "verify_cert_logs.py"), base, td, "--bin-dir", td,
        ])

        # 7. Archived production log audit (with exact deterministic parity check against live replay!)
        if args.logdir:
            run_step("7. Archived Production Log & Deterministic Replay Parity Audit", [
                py, "-I", os.path.join(base, "verify_cert_logs.py"), base, args.logdir, "--compare-logdir", td,
            ])

    # 6. Adversarial negative controls
    if not args.skip_neg:
        run_step("6. Adversarial Negative Controls & Mutation Suite", [
            py, "-I", os.path.join(base, "test_negative_controls.py"),
        ], env=env)

    print("\n" + "=" * 78)
    if args.skip_neg or not args.logdir:
        omitted = [s for s, off in (("negative controls", args.skip_neg), ("archived log audit", not args.logdir)) if off]
        print("VERIFY_ALL: PARTIAL PASS (skipped: " + ", ".join(omitted) + ")")
    else:
        print("VERIFY_ALL: PASS (100% full suite, 0 skips, live replay + archived log audit)")
    print("=" * 78)


if __name__ == "__main__":
    main()
