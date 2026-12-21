#!/usr/bin/env python3
"""
Adversarial Negative-Control & Mutation Test Suite for 3D Translative Polytope Packing (v1.0.0).
Verifies that EVERY single verification gate FAILS CLOSED with the exact expected diagnostic
under hostile perturbations (zero accidental crash/empty-file passes):
  [NC1-3]  Inward polytope perturbation (--facet-scale 0.996) on all 3 bodies -> FAIL at max_depth (rc=2)
  [NC4]    Upward polynomial constant shift (--coeff-shift 1.0) -> FAIL at max_depth (rc=2)
  [NC5]    Corrupted PSD diagonal entry in JSON -> verify_exact_translative.py rejects LDL^T pivot
  [NC6]    Corrupted tail-SOS identity (perturbed S1 entry) -> verify_exact_translative.py rejects tail residual
  [NC7]    Corrupted header coefficient interval -> verify_exact_translative.py rejects outward enclosure
  [NC8a-g] Header grammar & semantic injections:
           /* comment, #define prepend, same-line-count #define substitution, vertical tab (\v),
           octal term indices (010..015), negative sqrt(2) divisor (Python & C++), and invalid
           singleton CERT_R_TAIL / CERT_SQRT2 / CERT_SQRT3 enclosures (rejected fail-closed by C++)
  [NC9a-b] Compiled hostile FMA binaries: std::fma (all archs) + AArch64 fcmla.2d (on arm64) -> audit_fma.py rejects
  [NC10a-k] Corrupted production logs (hdr_sha256, tree_ok=0, facet_scale=0.99, gradual_underflow_ok=0,
           lossy decimal facet_scale/coeff_shift/wall_s=-1e-500, impossible n_terms/leaves_geom/wall_s,
           and impossible binary-tree leaf count leaves_eval=1,leaves_geom=0) -> verify_cert_logs.py rejects
  [NC11]   verify_all.py --logdir NONE -> MUST EXIT 2
  [NC12a-b] Python -O optimization mode -> verify_exact_translative.py & audit_fma.py reject
  [NC13a-b] Negative upper sqrt(2) endpoint (s2_hi_Q=-10, ceil=0.000000000) -> rejected by BOTH
           verify_exact_translative.py AND lean/gen_cert_lean.py
  [NC14]   Duplicate JSON key injection -> verify_exact_translative.py rejects
"""
import copy
import fractions
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run without -O / -OO")

F = fractions.Fraction
base = os.path.dirname(os.path.abspath(__file__))
cxx = os.environ.get("CXX", "c++")
py = sys.executable
passed = 0


def expect_fail(label, cmd, expected_rc=None, expect_substr=None):
    global passed
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    combined = (r.stdout or "") + "\n" + (r.stderr or "")
    if r.returncode == 0:
        raise SystemExit(f"NEGATIVE CONTROL FAILED (erroneously passed!): {label}\n{combined}")
    if expected_rc is not None and r.returncode != expected_rc:
        raise SystemExit(f"NEGATIVE CONTROL WRONG EXIT CODE ({r.returncode} != {expected_rc}): {label}\n{combined}")
    if expect_substr is not None and expect_substr.lower() not in combined.lower():
        raise SystemExit(
            f"NEGATIVE CONTROL WRONG DIAGNOSTIC for {label}:\n"
            f"  expected substring: {expect_substr!r}\n"
            f"  got output:\n{combined}"
        )
    passed += 1
    print(f"  [NC PASS #{passed:02d}] {label} -> rejected (rc={r.returncode})", flush=True)


def main():
    cxx_flags = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-frounding-math", "-ffp-contract=off", "-pthread", f"-I{base}"]

    with tempfile.TemporaryDirectory(prefix="translative_nc_") as td:
        # NC1-NC4: Compiled certifiers with inward facet perturbation & upward coeff shift
        for idx, body in enumerate(("cuboctahedron", "octahedron", "truncated_cube"), 1):
            bin_p = os.path.join(td, f"cert_{body}")
            subprocess.run([
                cxx, *cxx_flags,
                f'-DCERT_HEADER="certs/cert_{body}_d15.h"',
                os.path.join(base, "certify_translative_3d.cpp"),
                "-o", bin_p, "-lm",
            ], check=True)
            expect_fail(f"NC{idx}: inward facet perturbation (--facet-scale 0.996) on {body}",
                        [bin_p, "--threads", "4", "--facet-scale", "0.996"],
                        expected_rc=2, expect_substr=f"FAIL body={body} body_id={idx} depth=58")
            if idx == 1:
                expect_fail("NC4: upward polynomial shift (--coeff-shift 1.0) on cuboctahedron",
                            [bin_p, "--threads", "4", "--coeff-shift", "1.0"],
                            expected_rc=2, expect_substr="FAIL body=cuboctahedron body_id=1 depth=58")

        # NC5-NC6: Corrupted JSON certificates (PSD & tail-SOS)
        orig_json = os.path.join(base, "certs", "cert_cuboctahedron_d15.json")
        orig_hdr = os.path.join(base, "certs", "cert_cuboctahedron_d15.h")
        cert = json.load(open(orig_json, encoding="utf-8"))

        # NC5: Flip sign of a W_int diagonal entry (breaks LDL^T > 0!)
        c_psd = copy.deepcopy(cert)
        c_psd["W_int"]["A1u"][0][0] = -abs(c_psd["W_int"]["A1u"][0][0]) - 1
        p_psd = os.path.join(td, "bad_psd.json")
        json.dump(c_psd, open(p_psd, "w", encoding="utf-8"))
        expect_fail("NC5: corrupted PSD diagonal entry in JSON",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), p_psd, orig_hdr],
                    expect_substr="Non-positive LDL^T pivot")

        # NC6: Perturb S1_int entry slightly (still PD, but breaks exact tail-SOS identity!)
        c_sos = copy.deepcopy(cert)
        c_sos["S1_int"]["A1u"][0][0] += 1000
        p_sos = os.path.join(td, "bad_sos.json")
        json.dump(c_sos, open(p_sos, "w", encoding="utf-8"))
        expect_fail("NC6: corrupted tail-SOS polynomial identity in JSON",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), p_sos, orig_hdr],
                    expect_substr="Tail-SOS identity non-zero")

        # NC7: Shifted header interval missing exact-Q coefficient
        hdr_txt = open(orig_hdr, encoding="ascii").read()
        hdr_lines = hdr_txt.splitlines()
        bad_coeff_lines = list(hdr_lines)
        bad_coeff_lines[19] = "  {0, 0, 0, {999.0, 1000.0}},"
        p_bad_coeff = os.path.join(td, "bad_coeff.h")
        open(p_bad_coeff, "w", encoding="ascii").write("\n".join(bad_coeff_lines) + "\n")
        expect_fail("NC7: corrupted header coefficient interval missing exact-Q",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_bad_coeff],
                    expect_substr="Outward enclosure fail")

        # NC8a-d: Header canonical ASCII grammar injections
        p_inj_c = os.path.join(td, "inj_comment.h")
        open(p_inj_c, "w", encoding="ascii").write("/* injected */\n" + hdr_txt)
        expect_fail("NC8a: injected /* block comment in header",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_inj_c],
                    expect_substr="Forbidden C block comment")

        p_inj_m = os.path.join(td, "inj_macro.h")
        open(p_inj_m, "w", encoding="ascii").write("#define EVIL 1\n" + hdr_txt)
        expect_fail("NC8b: prepended #define macro in header",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_inj_m],
                    expect_substr="Unexpected header line count")

        same_len_lines = list(hdr_lines)
        same_len_lines[0] = "#define EVIL 1"
        p_inj_same = os.path.join(td, "inj_macro_samelen.h")
        open(p_inj_same, "w", encoding="ascii").write("\n".join(same_len_lines) + "\n")
        expect_fail("NC8c: same-line-count #define substitution in header",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_inj_same],
                    expect_substr="Header line 1 mismatch")

        p_inj_v = os.path.join(td, "inj_vtab.h")
        open(p_inj_v, "wb").write(hdr_txt.replace("struct", "struct\x0b", 1).encode("ascii"))
        expect_fail("NC8d: injected vertical tab (\\v) in header",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_inj_v],
                    expect_substr="non-printable ASCII")

        # NC8e (B02): Octal term indices (010..015) MUST be rejected by exact verifier!
        oct_json = os.path.join(base, "certs", "cert_octahedron_d15.json")
        oct_hdr = os.path.join(base, "certs", "cert_octahedron_d15.h")
        oct_txt = open(oct_hdr, encoding="ascii").read()
        for oct_idx in ("10", "11", "12", "13", "14", "15"):
            needle = f"  {{0, 0, {oct_idx}, "
            assert needle in oct_txt, f"Missing expected term prefix {needle!r}"
            mut_txt = oct_txt.replace(needle, f"  {{0, 0, 0{oct_idx}, ", 1)
            p_oct = os.path.join(td, f"octal_0{oct_idx}.h")
            open(p_oct, "w", encoding="ascii").write(mut_txt)
            expect_fail(f"NC8e-{oct_idx}: octal term index 0{oct_idx} in header",
                        [py, "-I", os.path.join(base, "verify_exact_translative.py"), oct_json, p_oct],
                        expect_substr="failed canonical decimal grammar")

        # NC8f (M01): Negative CERT_SQRT2.lo divisor MUST be rejected by BOTH Python verifier AND C++ certifier!
        neg_s2_lines = [
            "static constexpr CertIv CERT_SQRT2 = {-1.0, 1.4142135623730951};"
            if ln.startswith("static constexpr CertIv CERT_SQRT2 = ") else ln
            for ln in hdr_lines
        ]
        p_neg_s2 = os.path.join(td, "neg_sqrt2.h")
        open(p_neg_s2, "w", encoding="ascii").write("\n".join(neg_s2_lines) + "\n")
        expect_fail("NC8f-py: negative CERT_SQRT2.lo rejected by verify_exact_translative.py",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, p_neg_s2],
                    expect_substr="strictly positive ordered endpoints")
        bin_neg_s2 = os.path.join(td, "cert_neg_s2")
        subprocess.run([
            cxx, *cxx_flags, f"-I{td}",
            '-DCERT_HEADER="neg_sqrt2.h"',
            os.path.join(base, "certify_translative_3d.cpp"),
            "-o", bin_neg_s2, "-lm",
        ], check=True)
        expect_fail("NC8f-cpp: negative CERT_SQRT2.lo rejected fail-closed by C++ certifier",
                    [bin_neg_s2, "--threads", "2"],
                    expect_substr="Invalid positive geometry interval CERT_SQRT2")

        # NC8g (R2-M01): Invalid singleton CERT_R_TAIL / CERT_SQRT2 / CERT_SQRT3 MUST be rejected fail-closed by C++!
        oct_lines = oct_txt.splitlines()
        for tag_r, src_lines, target_key, bad_decl, exp_diag in [
            ("NC8g-1: octahedron singleton CERT_R_TAIL={3.1155,3.1155}", oct_lines,
             "static constexpr CertIv CERT_R_TAIL = ",
             "static constexpr CertIv CERT_R_TAIL = {3.1155, 3.1155};",
             "CERT_R_TAIL does not validly enclose sqrt(CERT_R2_TAIL)"),
            ("NC8g-2: octahedron shrunk CERT_R_TAIL={3.1154999999999995,3.1154999999999995}", oct_lines,
             "static constexpr CertIv CERT_R_TAIL = ",
             "static constexpr CertIv CERT_R_TAIL = {3.1154999999999995, 3.1154999999999995};",
             "CERT_R_TAIL does not validly enclose sqrt(CERT_R2_TAIL)"),
            ("NC8g-3: cuboctahedron singleton CERT_SQRT2={1.414213562373095,1.414213562373095}", hdr_lines,
             "static constexpr CertIv CERT_SQRT2 = ",
             "static constexpr CertIv CERT_SQRT2 = {1.414213562373095, 1.414213562373095};",
             "CERT_SQRT2 does not validly enclose sqrt(2)"),
            ("NC8g-4: cuboctahedron singleton CERT_SQRT3={1.7320508075688774,1.7320508075688774}", hdr_lines,
             "static constexpr CertIv CERT_SQRT3 = ",
             "static constexpr CertIv CERT_SQRT3 = {1.7320508075688774, 1.7320508075688774};",
             "CERT_SQRT3 does not validly enclose sqrt(3)"),
        ]:
            slug = tag_r.split(":")[0].replace("-", "_")
            mut_h = os.path.join(td, f"{slug}.h")
            mut_lines = [bad_decl if ln.startswith(target_key) else ln for ln in src_lines]
            open(mut_h, "w", encoding="ascii").write("\n".join(mut_lines) + "\n")
            bin_mut = os.path.join(td, f"bin_{slug}")
            subprocess.run([
                cxx, *cxx_flags, f"-I{td}",
                f'-DCERT_HEADER="{slug}.h"',
                os.path.join(base, "certify_translative_3d.cpp"),
                "-o", bin_mut, "-lm",
            ], check=True)
            expect_fail(f"{tag_r} rejected fail-closed by C++ certifier",
                        [bin_mut, "--threads", "2"],
                        expect_substr=exp_diag)

        # NC9a: Real compiled std::fma C++ binary MUST be caught by audit_fma.py!
        fma_cpp = os.path.join(td, "evil_fma.cpp")
        fma_bin = os.path.join(td, "evil_fma")
        open(fma_cpp, "w", encoding="utf-8").write(
            "#include <cmath>\n#include <cstdio>\n"
            "int main(int argc, char**) {\n"
            "  volatile double a = 1.1 + argc, b = 2.2, c = 3.3;\n"
            "  double r = std::fma(a, b, c) * a;\n"
            "  std::printf(\"%g\\n\", r);\n"
            "  return 0;\n"
            "}\n"
        )
        subprocess.run([cxx, "-O2", "-std=c++17", fma_cpp, "-o", fma_bin, "-lm"], check=True)
        assert os.path.isfile(fma_bin)
        expect_fail("NC9a: compiled std::fma C++ binary rejected by audit_fma.py",
                    [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), fma_bin],
                    expect_substr="ValueError: FMA")

        # NC9b (m02): On AArch64/arm64, compiled fcmla.2d complex fused arithmetic binary MUST be caught!
        if platform.machine().lower() in ("arm64", "aarch64"):
            fcmla_cpp = os.path.join(td, "evil_fcmla.cpp")
            fcmla_bin = os.path.join(td, "evil_fcmla")
            open(fcmla_cpp, "w", encoding="utf-8").write(
                "#include <cstdio>\n"
                "__attribute__((noinline)) double evil_c(double x) {\n"
                "  double out;\n"
                "  asm volatile(\n"
                "    \"movi v0.2d, #0\\n\"\n"
                "    \"movi v1.2d, #0\\n\"\n"
                "    \"movi v2.2d, #0\\n\"\n"
                "    \"fcmla v2.2d, v0.2d, v1.2d, #0\\n\"\n"
                "    \"fmul %d0, %d1, d2\\n\"\n"
                "    : \"=w\"(out) : \"w\"(x) : \"v0\", \"v1\", \"v2\");\n"
                "  return out;\n"
                "}\n"
                "int main(int argc, char**) { std::printf(\"%g\\n\", evil_c(1.5 + argc)); return 0; }\n"
            )
            subprocess.run([cxx, "-O2", "-std=c++17", fcmla_cpp, "-o", fcmla_bin], check=True)
            assert os.path.isfile(fcmla_bin)
            expect_fail("NC9b: compiled AArch64 fcmla.2d binary rejected by audit_fma.py",
                        [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), fcmla_bin],
                        expect_substr="fused=['fcmla.2d']")

        # NC10a-j: Corrupted production logs (including impossible metadata & lossy decimal perturbations!)
        log_dir = os.path.join(base, "logs")
        if os.path.isdir(log_dir):
            log_cases = [
                ("NC10a: tampered hdr_sha256 in log", "hdr_sha256=", "hdr_sha256=ZERO64", "hdr_sha256 mismatch"),
                ("NC10b: tree_ok=0 in log", "tree_ok=1", "tree_ok=0", "tree_ok != 1"),
                ("NC10c: facet_scale=0.99 in log", "facet_scale=1 ", "facet_scale=0.99 ", "exact facet_scale != 1"),
                ("NC10d: gradual_underflow_ok=0 in log", "gradual_underflow_ok=1", "gradual_underflow_ok=0", "gradual_underflow_ok != 1"),
                ("NC10e: lossy facet_scale=1.0000000000000000001 in log", "facet_scale=1 ", "facet_scale=1.0000000000000000001 ", "exact facet_scale != 1"),
                ("NC10f: lossy coeff_shift=1e-500 in log", "coeff_shift=0 ", "coeff_shift=1e-500 ", "exact coeff_shift != 0"),
                ("NC10g: impossible n_terms=0 in log", "n_terms=816", "n_terms=0", "n_terms != 816"),
                ("NC10h: impossible leaves_geom=-40 in log", "leaves_geom=670", "leaves_geom=-40", "not a canonical non-negative integer"),
                ("NC10i: non-numeric wall_s=nonsense in log", "wall_s=", "wall_s=NONSENSE", "not a valid decimal"),
                ("NC10j: negative underflowing wall_s=-1e-500 in log", "wall_s=", "wall_s=NEGSMALL", "negative wall_s"),
                ("NC10k: impossible 1-leaf binary-tree count in log", "leaves_eval=7941 leaves_geom=670", "leaves_eval=1 leaves_geom=0", "impossible binary-tree leaf count"),
            ]
            for idx_l, (tag, old_s, new_s, exp_err) in enumerate(log_cases):
                td_logs = os.path.join(td, f"logs_nc10_{idx_l}")
                shutil.copytree(log_dir, td_logs)
                lp = os.path.join(td_logs, "cert_octahedron_d15.log")
                txt = open(lp, encoding="utf-8").read()
                assert old_s in txt, f"Missing {old_s!r} in {lp}"
                if new_s == "hdr_sha256=ZERO64":
                    parts = txt.split("hdr_sha256=")
                    txt = parts[0] + "hdr_sha256=" + "0" * 64 + parts[1][64:]
                elif new_s == "wall_s=NONSENSE":
                    parts = txt.split("wall_s=")
                    rest = parts[1].split(" ", 1)[1]
                    txt = parts[0] + "wall_s=nonsense " + rest
                elif new_s == "wall_s=NEGSMALL":
                    parts = txt.split("wall_s=")
                    rest = parts[1].split(" ", 1)[1]
                    txt = parts[0] + "wall_s=-1e-500 " + rest
                else:
                    txt = txt.replace(old_s, new_s, 1)
                open(lp, "w", encoding="utf-8").write(txt)
                expect_fail(tag, [py, "-I", os.path.join(base, "verify_cert_logs.py"), base, td_logs],
                            expect_substr=exp_err)

        # NC11: verify_all.py --logdir NONE must exit 2
        expect_fail("NC11: verify_all.py --logdir NONE exits 2",
                    [py, "-I", os.path.join(base, "verify_all.py"), "--logdir", os.path.join(td, "NONEXISTENT")],
                    expected_rc=2, expect_substr="does not exist")

        # NC12: Python -O rejection
        expect_fail("NC12a: python3 -O rejected by verify_exact_translative.py",
                    [py, "-O", "-I", os.path.join(base, "verify_exact_translative.py"), orig_json, orig_hdr],
                    expect_substr="Omit -O and -OO")
        expect_fail("NC12b: python3 -O rejected by audit_fma.py",
                    [py, "-O", "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), "--test"],
                    expect_substr="without -O")

        # NC13 (B01): Negative s2_hi_Q=-10 with impossible 0.000000000 ceiling MUST fail in BOTH Python verifier & Lean generator!
        tc_json = os.path.join(base, "certs", "cert_truncated_cube_d15.json")
        tc_hdr = os.path.join(base, "certs", "cert_truncated_cube_d15.h")
        tc_cert = json.load(open(tc_json, encoding="utf-8"))
        c_neg = copy.deepcopy(tc_cert)
        c_neg["s2_hi_Q"] = "-10"
        c_neg["bound_hi_Q"] = str(
            -11 * F(c_neg["geom"]["vol_K_factor_q"]) * F(c_neg["f0_Q"]) / F(c_neg["g0_Q"]) / F(c_neg["pi32_lo_Q"])
        )
        c_neg["bound_ceil_9"] = "0.000000000"
        p_neg_json = os.path.join(td, "bad_neg_s2_tc.json")
        json.dump(c_neg, open(p_neg_json, "w", encoding="utf-8"))
        expect_fail("NC13a: negative s2_hi_Q=-10 / zero-bound rejected by verify_exact_translative.py",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), p_neg_json, tc_hdr],
                    expect_substr="Invalid positive sqrt(2) bracket")
        expect_fail("NC13b: negative s2_hi_Q=-10 / zero-bound rejected by lean/gen_cert_lean.py",
                    [py, "-I", "-c",
                     f"import sys; sys.path.insert(0, {os.path.join(base, 'lean')!r}); "
                     f"import gen_cert_lean as g; g.validate_cert_arithmetic({p_neg_json!r})"],
                    expect_substr="Invalid positive sqrt(2) bracket")

        # NC14 (M7): Duplicate JSON key injection MUST be rejected by verify_exact_translative.py!
        orig_json_txt = open(orig_json, encoding="utf-8").read()
        brace_idx = orig_json_txt.find("{")
        assert brace_idx >= 0
        dup_txt = orig_json_txt[:brace_idx + 1] + '"body":"cuboctahedron",' + orig_json_txt[brace_idx + 1:]
        p_dup_json = os.path.join(td, "dup_key.json")
        open(p_dup_json, "w", encoding="utf-8").write(dup_txt)
        expect_fail("NC14: duplicate JSON key rejected by verify_exact_translative.py",
                    [py, "-I", os.path.join(base, "verify_exact_translative.py"), p_dup_json, orig_hdr],
                    expect_substr="Duplicate JSON key")

    print(f"\n[NEGATIVE CONTROLS PASS] ALL {passed}/{passed} adversarial negative controls cleanly rejected with exact diagnostics!")


if __name__ == "__main__":
    main()
