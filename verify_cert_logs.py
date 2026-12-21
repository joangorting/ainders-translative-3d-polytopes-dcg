#!/usr/bin/env python3
"""
Production Proof-Log & SHA-256 Provenance Auditor for 3D Translative Polytope Packing (v1.0.0).

Verifies all 3 production logs in <logdir>:
  - cert_cuboctahedron_d15.log
  - cert_octahedron_d15.log
  - cert_truncated_cube_d15.log

Enforces:
  - Status == PASS and exact mandatory 20-key schema (no missing or unknown keys)
  - body, body_id, deg == 30, n_terms == 816, charts == 2, 1 <= threads <= 64
  - leaves_eval > 0, leaves_geom >= 0, 0 <= max_depth <= 62, finite wall_s >= 0
  - Binary-tree counter consistency: charts + max_depth <= leaves_eval + leaves_geom <= charts * 2^max_depth
  - tree_ok == 1, mass == expected == 0x00000000000000020000000000000000
  - gradual_underflow_ok == 1
  - Exact Decimal facet_scale == 1, exact Decimal coeff_shift == 0 (rejects any perturbed run!)
  - worst_ub < 0 (finite)
  - Exact hdr_sha256 match against bundle/certs/cert_<body>_d15.h
  - Exact src_sha256 match against bundle/certify_translative_3d.cpp
  - Valid 64-hex bin_sha256:
      * With --bin-dir: directly bound to the freshly compiled, FMA-audited executable on disk.
      * Without --bin-dir (archived logs): recorded provenance digest only (compiled binaries are
        not shipped in the source archive; authoritative verification binds fresh binaries via
        --bin-dir and checks exact deterministic replay parity via --compare-logdir).
"""
import argparse
import decimal
import hashlib
import math
import os
import re
import sys

if not __debug__:
    raise SystemExit("Run without -O / -OO")

BODIES = [
    ("cuboctahedron", 1),
    ("octahedron", 2),
    ("truncated_cube", 3),
]
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
UINT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")
REQUIRED_KEYS = {
    "body", "body_id", "deg", "n_terms", "charts", "threads",
    "leaves_eval", "leaves_geom", "max_depth", "worst_ub",
    "tree_ok", "mass", "expected", "wall_s", "gradual_underflow_ok",
    "facet_scale", "coeff_shift", "bin_sha256", "hdr_sha256", "src_sha256",
}
DETERMINISTIC_KEYS = (
    "body", "body_id", "deg", "n_terms", "charts",
    "leaves_eval", "leaves_geom", "max_depth", "worst_ub",
    "tree_ok", "mass", "expected", "gradual_underflow_ok",
    "facet_scale", "coeff_shift", "hdr_sha256", "src_sha256",
)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"LOG AUDIT FAIL: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_uint(kv, key, log_path):
    val = kv.get(key, "")
    check(UINT_RE.fullmatch(val) is not None, f"{log_path}: {key} is not a canonical non-negative integer ({val!r})")
    return int(val)


def parse_finite_float(kv, key, log_path):
    val = kv.get(key, "")
    try:
        x = float(val)
    except ValueError:
        check(False, f"{log_path}: {key} is not a valid float ({val!r})")
    check(math.isfinite(x), f"{log_path}: {key} is not finite ({val!r})")
    return x


def parse_exact_decimal(kv, key, log_path):
    val = kv.get(key, "")
    try:
        d = decimal.Decimal(val)
    except decimal.InvalidOperation:
        check(False, f"{log_path}: {key} is not a valid decimal ({val!r})")
    check(d.is_finite(), f"{log_path}: {key} is not a finite decimal ({val!r})")
    return d


def parse_log_file(log_path: str):
    lines = [ln.strip() for ln in open(log_path, encoding="utf-8").read().splitlines() if ln.strip()]
    check(len(lines) == 1, f"{log_path}: expected 1 summary line, got {len(lines)}")
    toks = lines[0].split()
    check(toks and toks[0] == "PASS", f"{log_path}: status is not PASS ({toks[0] if toks else 'empty'})")
    kv = {}
    for tok in toks[1:]:
        check("=" in tok, f"{log_path}: malformed token {tok!r}")
        k, v = tok.split("=", 1)
        check(k not in kv, f"{log_path}: duplicate key {k}")
        kv[k] = v
    missing = sorted(REQUIRED_KEYS - set(kv.keys()))
    extra = sorted(set(kv.keys()) - REQUIRED_KEYS)
    check(not missing and not extra, f"{log_path}: schema mismatch missing={missing} extra={extra}")
    return kv


def audit_logs(bundle_dir: str, logdir: str, bin_dir: str = None, compare_logdir: str = None):
    check(os.path.isdir(logdir), f"Log directory does not exist: {logdir}")
    src_path = os.path.join(bundle_dir, "certify_translative_3d.cpp")
    expected_src_sha = sha256_file(src_path)

    for body, expected_id in BODIES:
        hdr_path = os.path.join(bundle_dir, "certs", f"cert_{body}_d15.h")
        log_path = os.path.join(logdir, f"cert_{body}_d15.log")
        check(os.path.isfile(hdr_path), f"Missing header: {hdr_path}")
        check(os.path.isfile(log_path), f"Missing log: {log_path}")
        expected_hdr_sha = sha256_file(hdr_path)

        kv = parse_log_file(log_path)

        check(kv["body"] == body, f"{log_path}: body mismatch {kv['body']}")
        check(parse_uint(kv, "body_id", log_path) == expected_id, f"{log_path}: body_id mismatch")
        check(parse_uint(kv, "deg", log_path) == 30, f"{log_path}: deg != 30")
        check(parse_uint(kv, "n_terms", log_path) == 816, f"{log_path}: n_terms != 816")
        check(parse_uint(kv, "charts", log_path) == 2, f"{log_path}: charts != 2")
        threads = parse_uint(kv, "threads", log_path)
        check(1 <= threads <= 64, f"{log_path}: threads out of range ({threads})")
        leaves_eval = parse_uint(kv, "leaves_eval", log_path)
        leaves_geom = parse_uint(kv, "leaves_geom", log_path)
        max_depth = parse_uint(kv, "max_depth", log_path)
        check(leaves_eval > 0, f"{log_path}: leaves_eval <= 0")
        check(leaves_geom >= 0, f"{log_path}: leaves_geom < 0")
        check(0 <= max_depth <= 62, f"{log_path}: max_depth out of range ({max_depth})")
        total_leaves = leaves_eval + leaves_geom
        check(total_leaves >= 2 + max_depth,
              f"{log_path}: impossible binary-tree leaf count ({total_leaves} < charts+max_depth={2 + max_depth})")
        check(total_leaves <= (2 << max_depth),
              f"{log_path}: impossible binary-tree leaf count ({total_leaves} > charts*2^max_depth={2 << max_depth})")
        check(parse_uint(kv, "tree_ok", log_path) == 1, f"{log_path}: tree_ok != 1")
        check(kv["mass"] == "0x00000000000000020000000000000000", f"{log_path}: mass mismatch {kv['mass']}")
        check(kv["expected"] == kv["mass"], f"{log_path}: mass != expected")
        wall_s = parse_exact_decimal(kv, "wall_s", log_path)
        check(not wall_s.is_signed() and wall_s >= decimal.Decimal(0), f"{log_path}: negative wall_s ({kv['wall_s']!r})")
        check(parse_uint(kv, "gradual_underflow_ok", log_path) == 1, f"{log_path}: gradual_underflow_ok != 1")
        fscale = parse_exact_decimal(kv, "facet_scale", log_path)
        cshift = parse_exact_decimal(kv, "coeff_shift", log_path)
        check(fscale == decimal.Decimal(1), f"{log_path}: exact facet_scale != 1 ({kv['facet_scale']!r})")
        check(cshift == decimal.Decimal(0), f"{log_path}: exact coeff_shift != 0 ({kv['coeff_shift']!r})")
        wub = parse_finite_float(kv, "worst_ub", log_path)
        check(wub < 0.0, f"{log_path}: worst_ub not strictly negative ({wub})")
        check(HEX64_RE.fullmatch(kv["bin_sha256"]) is not None, f"{log_path}: invalid bin_sha256")
        check(kv["hdr_sha256"] == expected_hdr_sha, f"{log_path}: hdr_sha256 mismatch")
        check(kv["src_sha256"] == expected_src_sha, f"{log_path}: src_sha256 mismatch")

        bin_note = "archived_bin_sha256(record_only)"
        if bin_dir is not None:
            bin_path = os.path.join(bin_dir, f"certify_{body}_d15")
            check(os.path.isfile(bin_path), f"Missing expected binary for bin_sha256 binding: {bin_path}")
            actual_bin_sha = sha256_file(bin_path)
            check(kv["bin_sha256"] == actual_bin_sha,
                  f"{log_path}: bin_sha256 mismatch ({kv['bin_sha256']} != {actual_bin_sha})")
            bin_note = "live_bin_sha256=MATCH"

        if compare_logdir is not None:
            ref_path = os.path.join(compare_logdir, f"cert_{body}_d15.log")
            check(os.path.isfile(ref_path), f"Missing comparison log: {ref_path}")
            ref_kv = parse_log_file(ref_path)
            for dk in DETERMINISTIC_KEYS:
                check(kv[dk] == ref_kv[dk],
                      f"{log_path}: deterministic field {dk} differs from fresh replay ({kv[dk]!r} != {ref_kv[dk]!r})")
            bin_note += "+replay_parity=EXACT"

        print(f"  [LOG PASS] {body}: leaves_eval={leaves_eval}, leaves_geom={leaves_geom}, "
              f"depth={max_depth}, worst_ub={kv['worst_ub']}, wall_s={kv['wall_s']}s, "
              f"tree_ok=1, hdr/src_sha256=OK, {bin_note}")
    print("[CERT LOG AUDIT PASS] All 3 production logs verified with exact schema & SHA-256 provenance!")


def main():
    ap = argparse.ArgumentParser(description="Audit 3D translative polytope certification logs")
    ap.add_argument("bundle_dir")
    ap.add_argument("logdir")
    ap.add_argument("--bin-dir", default=None, help="Bind each log bin_sha256 directly to audited executable in bin-dir")
    ap.add_argument("--compare-logdir", default=None, help="Verify exact parity of deterministic proof fields against replay logdir")
    args = ap.parse_args()
    audit_logs(args.bundle_dir, args.logdir, bin_dir=args.bin_dir, compare_logdir=args.compare_logdir)


if __name__ == "__main__":
    main()
