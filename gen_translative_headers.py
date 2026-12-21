#!/usr/bin/env python3
"""
Deterministic Canonical ASCII Header Generator for 3D Translative O_h Polytope Certificates.

Reads an exact-Q certificate JSON (certs/cert_<body_name>_d15.json) and emits a strict
pure-ASCII C++17 header containing:
  - Exact outward-rounded binary64 intervals (CertIv {lo, hi}) for every rational even-Hermite
    coefficient c_even_herm_Q[idx] (verified: Fraction(lo) <= exact_Q <= Fraction(hi)).
  - Exact dyadic recurrence coefficients for p_k(z) = H_{2k}(sqrt(2)*z) / D_{2k} in Q[z^2]
    (verified exact in binary64: Fraction(val) == exact_Q!).
  - Exact outward-rounded geometry enclosures for the body facets, R_tail^2, R_tail, sqrt(2), sqrt(3).
  - Canonical ASCII-only format (no comments with /*, no vertical tabs, no extra preprocessor directives)
    validated by verify_exact_translative.py.
"""
import fractions
import json
import math
import sys

if not __debug__:
    raise SystemExit("Run without -O / -OO")

F = fractions.Fraction

BODY_IDS = {
    "cuboctahedron": 1,
    "octahedron": 2,
    "truncated_cube": 3,
}


def check(cond, msg):
    if not cond:
        raise SystemExit(f"HDR GEN FAIL: {msg}")


def exact_dyadic_scale(n: int) -> int:
    val = (1 << n) * math.factorial(n)
    return 1 << ((val.bit_length() - 1) // 2)


def rat_to_iv_exact(q: F):
    """Exact outward-rounded binary64 enclosure [lo, hi] with Fraction(lo) <= q <= Fraction(hi)."""
    if q == 0:
        return 0.0, 0.0
    x = float(q)
    fx = F(x)
    if fx == q:
        lo, hi = x, x
    elif fx < q:
        lo = x
        hi = math.nextafter(x, math.inf)
    else:
        hi = x
        lo = math.nextafter(x, -math.inf)
    while F(lo) > q:
        lo = math.nextafter(lo, -math.inf)
    while F(hi) < q:
        hi = math.nextafter(hi, math.inf)
    check(math.isfinite(lo) and math.isfinite(hi), f"Non-finite enclosure for {q}")
    check(F(lo) <= q <= F(hi), f"Enclosure failed for {q}")
    return lo, hi


def mul_up_exact(a: float, b: float) -> float:
    ex = F(a) * F(b)
    x = float(ex)
    while F(x) < ex:
        x = math.nextafter(x, math.inf)
    return x


def mul_dn_exact(a: float, b: float) -> float:
    ex = F(a) * F(b)
    x = float(ex)
    while F(x) > ex:
        x = math.nextafter(x, -math.inf)
    return x


def sqrt_rat_to_iv_exact(q: F, lo_bound: float = None, hi_bound: float = None):
    """Exact outward-rounded binary64 enclosure [lo, hi] for sqrt(q), q > 0:
    0 < lo <= hi, lo^2 <= q <= hi^2, and hardware-verifiable mul_up(lo,lo) <= lo_bound,
    mul_dn(hi,hi) >= hi_bound."""
    check(q > 0, f"sqrt argument must be strictly positive: {q}")
    q_lo_f, q_hi_f = rat_to_iv_exact(q)
    tgt_lo = q_lo_f if lo_bound is None else lo_bound
    tgt_hi = q_hi_f if hi_bound is None else hi_bound
    x = math.sqrt(float(q))
    lo = x
    hi = x
    while F(lo) * F(lo) > q or mul_up_exact(lo, lo) > tgt_lo:
        lo = math.nextafter(lo, -math.inf)
    while F(hi) * F(hi) < q or mul_dn_exact(hi, hi) < tgt_hi:
        hi = math.nextafter(hi, math.inf)
    check(lo > 0.0 and lo <= hi and math.isfinite(lo) and math.isfinite(hi), f"Invalid sqrt enclosure for {q}")
    check(F(lo) * F(lo) <= q <= F(hi) * F(hi), f"sqrt enclosure bracket failed for {q}")
    check(mul_up_exact(lo, lo) <= tgt_lo and mul_dn_exact(hi, hi) >= tgt_hi,
          f"Hardware outward sqrt enclosure failed for {q}")
    return lo, hi


def fmt_d(x: float) -> str:
    if x == 0.0:
        return "0.0"
    s = repr(float(x))
    check(float(s) == x, f"Non-round-trip float repr: {x}")
    return s


def fmt_iv(lo: float, hi: float) -> str:
    return "{" + fmt_d(lo) + ", " + fmt_d(hi) + "}"


def render_header_text(cert: dict):
    """Render the deterministic canonical ASCII header text for a certificate dict."""
    body = cert["body"]
    check(body in BODY_IDS, f"Unknown body: {body}")
    body_id = BODY_IDS[body]
    d = int(cert["d"])
    check(d >= 1, f"Invalid degree half: {d}")
    triples = cert["triples"]
    c_herm_q = [F(s) for s in cert["c_even_herm_Q"]]
    check(len(triples) == len(c_herm_q), "triples and c_even_herm_Q length mismatch")

    # Expand O_h-invariant orbits into explicit (k1, k2, k3, coeff_Q) terms where k_i = e_i / 2
    terms = []
    for idx, t in enumerate(triples):
        cq = c_herm_q[idx]
        if cq == 0:
            continue
        check(all((e & 1) == 0 for e in t), f"Odd exponent in triple {t}")
        k = (t[0] // 2, t[1] // 2, t[2] // 2)
        perms = sorted(set([
            (k[0], k[1], k[2]), (k[0], k[2], k[1]),
            (k[1], k[0], k[2]), (k[1], k[2], k[0]),
            (k[2], k[0], k[1]), (k[2], k[1], k[0]),
        ]))
        lo, hi = rat_to_iv_exact(cq)
        for p in perms:
            terms.append((p[0], p[1], p[2], lo, hi))
    # Sort by (k1, k2, k3) for cache-friendly factored evaluation
    terms.sort(key=lambda x: (x[0], x[1], x[2]))

    # Exact dyadic recurrence constants for q_k(t) = H_{2k}(sqrt(2)*z) / D_{2k}, t = z^2:
    #   q_0(t) = 1
    #   q_1(t) = ALPHA[0] * t - BETA[0]
    #   q_{k+1}(t) = (ALPHA[k] * t - BETA[k]) * q_k(t) - GAMMA[k] * q_{k-1}(t), k = 1..d-1
    D = [exact_dyadic_scale(2 * k) for k in range(d + 1)]
    alpha_list = []
    beta_list = []
    gamma_list = []
    for k in range(d):
        if k == 0:
            a_q = F(8, D[1])
            b_q = F(2, D[1])
            g_q = F(0)
        else:
            a_q = F(8 * D[k], D[k + 1])
            b_q = F((8 * k + 2) * D[k], D[k + 1])
            g_q = F(8 * k * (2 * k - 1) * D[k - 1], D[k + 1])
        af, bf, gf = float(a_q), float(b_q), float(g_q)
        check(F(af) == a_q and F(bf) == b_q and F(gf) == g_q, f"Recurrence coeff not exact binary64 at k={k}")
        alpha_list.append(af)
        beta_list.append(bf)
        gamma_list.append(gf)

    # Exact geometry intervals (strictly positive lower endpoints enforced)
    geom = cert["geom"]
    R2_q = F(geom["R2_q"])
    check(R2_q > 0, f"R2_q must be positive: {R2_q}")
    r2_lo, r2_hi = rat_to_iv_exact(R2_q)
    rt_lo, rt_hi = sqrt_rat_to_iv_exact(R2_q, lo_bound=r2_lo, hi_bound=r2_hi)
    s2_lo, s2_hi = sqrt_rat_to_iv_exact(F(2), lo_bound=2.0, hi_bound=2.0)
    s3_lo, s3_hi = sqrt_rat_to_iv_exact(F(3), lo_bound=3.0, hi_bound=3.0)

    if body == "cuboctahedron":
        q_p = F(geom["q_param"])
        check(q_p > 0, f"q_param must be positive: {q_p}")
        h1_lo, h1_hi = rat_to_iv_exact(q_p)
        h2_lo, h2_hi = rat_to_iv_exact(2 * q_p)
        scut_lo, scut_hi = h2_lo, h2_hi
    elif body == "octahedron":
        rp = F(geom["R_poly_q"])
        check(rp > 0, f"R_poly_q must be positive: {rp}")
        h1_lo, h1_hi = rat_to_iv_exact(rp)
        h2_lo, h2_hi = h1_lo, h1_hi
        scut_lo, scut_hi = rat_to_iv_exact(F(105, 100) * rp)
    elif body == "truncated_cube":
        q_p = F(geom["q_param"])
        check(q_p > 0, f"q_param must be positive: {q_p}")
        h1_lo, h1_hi = rat_to_iv_exact(q_p)
        s2_q_lo = F(cert["s2_lo_Q"])
        s2_q_hi = F(cert["s2_hi_Q"])
        check(0 < s2_q_lo < s2_q_hi and s2_q_lo * s2_q_lo < 2 < s2_q_hi * s2_q_hi,
              f"Invalid positive sqrt(2) bracket: [{s2_q_lo}, {s2_q_hi}]")
        h2_lo, _ = rat_to_iv_exact((1 + s2_q_lo) * q_p)
        _, h2_hi = rat_to_iv_exact((1 + s2_q_hi) * q_p)
        scut_lo, scut_hi = h2_lo, h2_hi
    else:
        raise ValueError(body)

    check(r2_lo > 0 and rt_lo > 0 and s2_lo > 0 and s3_lo > 0, "Positive geometry interval violation")
    check(h1_lo > 0 and h2_lo > 0 and scut_lo > 0, "Positive facet interval violation")

    lines = [
        "// AUTO-GENERATED CANONICAL TRANSLATIVE 3D CERTIFICATE HEADER",
        "#pragma once",
        "#include <cstdint>",
        "struct CertIv { double lo; double hi; };",
        "struct CertTerm { int k1; int k2; int k3; CertIv c; };",
        f"static constexpr int CERT_BODY_ID = {body_id};",
        f"static constexpr int CERT_DEG_HALF = {d};",
        f"static constexpr int CERT_N_TERMS = {len(terms)};",
        f"static constexpr CertIv CERT_R2_TAIL = {fmt_iv(r2_lo, r2_hi)};",
        f"static constexpr CertIv CERT_R_TAIL = {fmt_iv(rt_lo, rt_hi)};",
        f"static constexpr CertIv CERT_H1 = {fmt_iv(h1_lo, h1_hi)};",
        f"static constexpr CertIv CERT_H2 = {fmt_iv(h2_lo, h2_hi)};",
        f"static constexpr CertIv CERT_SCUT = {fmt_iv(scut_lo, scut_hi)};",
        f"static constexpr CertIv CERT_SQRT2 = {fmt_iv(s2_lo, s2_hi)};",
        f"static constexpr CertIv CERT_SQRT3 = {fmt_iv(s3_lo, s3_hi)};",
        f"static constexpr double CERT_REC_ALPHA[{d}] = {{" + ", ".join(fmt_d(v) for v in alpha_list) + "};",
        f"static constexpr double CERT_REC_BETA[{d}] = {{" + ", ".join(fmt_d(v) for v in beta_list) + "};",
        f"static constexpr double CERT_REC_GAMMA[{d}] = {{" + ", ".join(fmt_d(v) for v in gamma_list) + "};",
        f"static constexpr CertTerm CERT_TERMS[{len(terms)}] = {{",
    ]
    for k1, k2, k3, lo, hi in terms:
        lines.append(f"  {{{k1}, {k2}, {k3}, {fmt_iv(lo, hi)}}},")
    lines.append("};")

    out_text = "\n".join(lines) + "\n"
    # Verify strict printable ASCII only (no \v, \f, \r, or non-ASCII, no /*)
    check(all(ch == "\n" or (32 <= ord(ch) <= 126) for ch in out_text), "Non-printable ASCII generated")
    check("/*" not in out_text, "Block comment generated")
    return out_text, body, body_id, d, len(terms)


def generate_header(json_path: str, hdr_path: str):
    with open(json_path, encoding="utf-8") as fp:
        cert = json.load(fp)
    out_text, body, body_id, d, n_terms = render_header_text(cert)
    with open(hdr_path, "w", encoding="ascii") as fp:
        fp.write(out_text)
    print(f"[HDR GEN PASS] {hdr_path}: body={body} (id={body_id}), d={d}, terms={n_terms}, bytes={len(out_text)}")


def main():
    if len(sys.argv) != 3:
        sys.exit("Usage: gen_translative_headers.py <cert.json> <cert.h>")
    generate_header(sys.argv[1], sys.argv[2])


if __name__ == "__main__":
    main()
