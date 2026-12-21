#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact Rational Verifier (Python stdlib ONLY!)
for 3D Translative O_h Polytope Packing Upper Bounds (v1.0.0, d=15 / degree 30).

Rejects -O/-OO; uses explicit check() gates (zero assert).
Independently verifies ALL 7 EXACT-Q GATES for a given (cert.json, cert.h) pair:
  [1/7] Strict full-file canonical ASCII header grammar (rejects non-ASCII, /*, extra directives/macros,
        octal term indices, negative sqrt divisors), outward-rounding binary64 enclosures, and byte parity
  [2/7] Exact-Q LDL^T > 0 across all 30 PSD blocks (10 W + 10 S1 + 10 S2 = 971 pivots > 0, exact L D L^T == M)
  [3/7] Independent exact-Q Hermite-Fourier reconstruction from W_int (zero pi!) matching g_tilde_raw_Q, f0_Q, g0_Q
  [4/7] Exact-Q Tail-SOS polynomial identity: g_tilde(z) + (||z||^2 - R_tail^2)*q1(z) + q2(z) == 0 in Q[z1,z2,z3]
  [5/7] Independent exact-Q even-Hermite basis conversion round-trip matching g_tilde_raw_Q across all M=174 monomials
  [6/7] Machin exact-Q pi^(3/2) lower bound, positive sqrt(2) bracket, exact volumes (including vol(T)=(2/5)vol(K_co)),
        exact R_tail^2 > R_poly^2, exact bound_hi_Q match, and tight 9-digit ceiling verification
  [7/7] Exact-Q / Q(sqrt(2)) critical contact-point regression gate (verifying P(z) < 0 strictly in exact
        Fraction / Q(sqrt(2)) on genuine optimal lattice contacts, facet centers, edge midpoints, and vertices)
"""
import fractions
import json
import math
import os
import re
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction
IRREP_NAMES = ["A1g", "A2g", "Eg", "A2u", "A1u", "Eu", "T1u", "T2u", "T2g", "T1g"]
BODY_IDS = {"cuboctahedron": 1, "octahedron": 2, "truncated_cube": 3}
EXPECTED_RELEASE_D = 15
EXPECTED_RELEASE_DEG = 30
EXPECTED_RELEASE_DEN = 10 ** 14
EXPECTED_RELEASE_CEILS = {
    "cuboctahedron": ("0.918912684", "0.367565074"),
    "octahedron": ("0.950481232", None),
    "truncated_cube": ("0.976556065", None),
}
CANON_JSON_RE = re.compile(r"^cert_([a-z_]+)_d(\d+)\.json$")
CANON_HDR_RE = re.compile(r"^cert_([a-z_]+)_d(\d+)\.h$")
IDX_RE = r"(?:0|[1-9][0-9]*)"
NUM_RE = r"-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?"
IV_RE = rf"\{{\s*({NUM_RE})\s*,\s*({NUM_RE})\s*\}}"
CEIL9_RE = re.compile(r"^0\.[0-9]{9}$")


def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFY FAIL: {msg}")


def load_json_no_duplicate_keys(path: str):
    def hook(pairs):
        obj = {}
        for k, v in pairs:
            check(k not in obj, f"Duplicate JSON key {k!r} in {path}")
            obj[k] = v
        return obj
    with open(path, encoding="utf-8") as fp:
        return json.load(fp, object_pairs_hook=hook)


# ===========================================================================
# 1. Exact-Q Hermite, Dyadic Scaling, Fourier Product, & O_h Irrep Algebra
# ===========================================================================
def exact_hermite_poly(n: int):
    if n == 0:
        return [F(1)]
    if n == 1:
        return [F(0), F(2)]
    h2, h1 = [F(1)], [F(0), F(2)]
    for k in range(1, n):
        cur = [F(0)] * (k + 2)
        for i, v in enumerate(h1):
            cur[i + 1] += 2 * v
        for i, v in enumerate(h2):
            cur[i] -= 2 * k * v
        h2, h1 = h1, cur
    return h1


def exact_dyadic_scale(n: int) -> int:
    val = (1 << n) * math.factorial(n)
    return 1 << ((val.bit_length() - 1) // 2)


def exact_poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b == 0:
                continue
            out[i + j] += a * b
    return out


def exact_1d_fourier_product(a: int, b: int):
    check(((a + b) & 1) == 0, f"Odd a+b in exact_1d_fourier_product: {a},{b}")
    deg = a + b
    pref = F((-4) ** (deg // 2))
    out = [F(0)] * (deg + 1)
    for k in range(min(a, b) + 1):
        c_comb = math.comb(a, k) * math.comb(b, k) * math.factorial(k)
        out[deg - 2 * k] = pref * F(c_comb) * (F(-1, 2) ** k)
    return out


def exact_even_hermite_p_poly(k: int):
    H = [[F(1)]]
    if k >= 1:
        H.append([F(-2), F(8)])
    for j in range(1, k):
        prev2, prev1 = H[j - 1], H[j]
        cur = [F(0)] * (j + 2)
        for m, v in enumerate(prev1):
            cur[m + 1] += 8 * v
            cur[m] -= (8 * j + 2) * v
        c2 = 8 * j * (2 * j - 1)
        for m, v in enumerate(prev2):
            cur[m] -= c2 * v
        H.append(cur)
    D2k = exact_dyadic_scale(2 * k)
    return [v / D2k for v in H[k]]


def build_oh_exact_algebra(d: int):
    triples, orbits, lookup = [], [], {}
    for m in range(d + 1):
        for k1 in range(m, -1, -1):
            for k2 in range(min(k1, m - k1), -1, -1):
                k3 = m - k1 - k2
                if k3 > k2:
                    continue
                t = (2 * k1, 2 * k2, 2 * k3)
                perms = sorted(set([
                    (t[0], t[1], t[2]), (t[0], t[2], t[1]),
                    (t[1], t[0], t[2]), (t[1], t[2], t[0]),
                    (t[2], t[0], t[1]), (t[2], t[1], t[0]),
                ]))
                idx = len(triples)
                triples.append(t)
                orbits.append(perms)
                for p in perms:
                    lookup[p] = idx

    H_ex = [exact_hermite_poly(a) for a in range(d + 1)]
    D_sc = [exact_dyadic_scale(a) for a in range(d + 1)]
    P_prod, P_ft = {}, {}
    for a in range(d + 1):
        for b in range(d + 1):
            if ((a + b) & 1) == 0:
                inv_D = F(1, D_sc[a] * D_sc[b])
                P_prod[(a, b)] = [v * inv_D for v in exact_poly_mul(H_ex[a], H_ex[b])]
                P_ft[(a, b)] = [v * inv_D for v in exact_1d_fourier_product(a, b)]

    def make_blocks(deg_lim):
        blocks = {k: [] for k in IRREP_NAMES}

        def add_s3(a, b, c, triv, sgn, std):
            if a == b == c:
                blocks[triv].append(("1", [[(F(1), (a, a, a))]]))
            elif a == b or b == c:
                p1, p2, p3 = ((c, a, a), (a, c, a), (a, a, c)) if a == b else ((a, b, b), (b, a, b), (b, b, a))
                blocks[triv].append(("1", [[(F(1), p1), (F(1), p2), (F(1), p3)]]))
                e1 = [(F(1), p1), (F(-1), p2)]
                e2 = [(F(1), p1), (F(1), p2), (F(-2), p3)]
                blocks[std].append(("Esym", [e1, e2]))
            else:
                ep = [(a, b, c), (b, c, a), (c, a, b)]
                op = [(b, a, c), (a, c, b), (c, b, a)]
                blocks[triv].append(("1", [[(F(1), p) for p in ep + op]]))
                blocks[sgn].append(("1", [[(F(1), p) for p in ep] + [(F(-1), p) for p in op]]))
                e1_s = [(F(1), (a, b, c)), (F(1), (a, c, b)), (F(-1), (b, a, c)), (F(-1), (c, a, b))]
                e2_s = [
                    (F(1), (a, b, c)), (F(1), (a, c, b)),
                    (F(1), (b, a, c)), (F(1), (c, a, b)),
                    (F(-2), (b, c, a)), (F(-2), (c, b, a)),
                ]
                blocks[std].append(("Esym", [e1_s, e2_s]))
                f1_a = [
                    (F(1), (a, b, c)), (F(-1), (a, c, b)),
                    (F(1), (c, a, b)), (F(-1), (b, a, c)),
                    (F(-2), (b, c, a)), (F(2), (c, b, a)),
                ]
                f2_a = [(F(-1), (a, b, c)), (F(1), (a, c, b)), (F(1), (c, a, b)), (F(-1), (b, a, c))]
                blocks[std].append(("Eanti", [f1_a, f2_a]))

        for a in range(deg_lim + 1):
            for b in range(a + 1):
                for c in range(b + 1):
                    if a + b + c > deg_lim:
                        continue
                    pa, pb, pc = a & 1, b & 1, c & 1
                    if pa == pb == pc == 0:
                        add_s3(a, b, c, "A1g", "A2g", "Eg")
                    elif pa == pb == pc == 1:
                        add_s3(a, b, c, "A2u", "A1u", "Eu")

        for special in range(deg_lim + 1):
            p_spec = special & 1
            for u in range(deg_lim + 1):
                if (u & 1) == p_spec:
                    continue
                for v in range(u + 1):
                    if (v & 1) == p_spec:
                        continue
                    if special + u + v > deg_lim:
                        continue
                    sym_name = "T1u" if p_spec == 1 else "T2g"
                    anti_name = "T2u" if p_spec == 1 else "T1g"
                    if u == v:
                        blocks[sym_name].append(("1", [
                            [(F(1), (special, u, u))],
                            [(F(1), (u, special, u))],
                            [(F(1), (u, u, special))],
                        ]))
                    else:
                        blocks[sym_name].append(("1", [
                            [(F(1), (special, u, v)), (F(1), (special, v, u))],
                            [(F(1), (u, special, v)), (F(1), (v, special, u))],
                            [(F(1), (u, v, special)), (F(1), (v, u, special))],
                        ]))
                        blocks[anti_name].append(("1", [
                            [(F(1), (special, u, v)), (F(-1), (special, v, u))],
                            [(F(1), (v, special, u)), (F(-1), (u, special, v))],
                            [(F(1), (u, v, special)), (F(-1), (v, u, special))],
                        ]))
        return blocks

    return {
        "d": d, "M": len(triples), "triples": triples, "orbits": orbits, "lookup": lookup,
        "P_prod": P_prod, "P_ft": P_ft,
        "blocks_d": make_blocks(d), "blocks_dm1": make_blocks(d - 1),
    }


def eval_gram_to_monomials(blocks_q, mats_q, lookup, M, P_1d):
    def comp_weights(t1, t2):
        if t1 == "1":
            return None
        if t1 == "Esym" and t2 == "Esym":
            return (F(1), F(1, 3))
        if t1 == "Eanti" and t2 == "Eanti":
            return (F(1), F(3))
        return (F(1), F(1))

    raw = [F(0)] * M
    for name in IRREP_NAMES:
        entries = blocks_q[name]
        m = len(entries)
        W = mats_q[name]
        check(len(W) == m, f"Block {name} size mismatch: {len(W)} vs {m}")
        pair_w = {}
        for r in range(m):
            tr, vr = entries[r]
            for s in range(r, m):
                w_rs = W[r][s]
                if w_rs == 0:
                    continue
                mult = F(1) if r == s else F(2)
                ts, vs = entries[s]
                cw = comp_weights(tr, ts)
                for i in range(len(vr)):
                    wi = mult * w_rs * (F(1) if cw is None else cw[i])
                    if wi == 0:
                        continue
                    for cr, abc1 in vr[i]:
                        for cs, abc2 in vs[i]:
                            if ((abc1[0] + abc2[0]) & 1) or ((abc1[1] + abc2[1]) & 1) or ((abc1[2] + abc2[2]) & 1):
                                continue
                            key = (abc1, abc2) if abc1 <= abc2 else (abc2, abc1)
                            pair_w[key] = pair_w.get(key, F(0)) + wi * cr * cs
        for ((a1, a2, a3), (b1, b2, b3)), w in pair_w.items():
            if w == 0:
                continue
            p1, p2, p3 = P_1d[(a1, b1)], P_1d[(a2, b2)], P_1d[(a3, b3)]
            for e1 in range(0, len(p1), 2):
                c1 = p1[e1]
                if c1 == 0:
                    continue
                wc1 = w * c1
                for e2 in range(0, len(p2), 2):
                    c2 = p2[e2]
                    if c2 == 0:
                        continue
                    wc12 = wc1 * c2
                    for e3 in range(0, len(p3), 2):
                        c3 = p3[e3]
                        if c3 == 0:
                            continue
                        raw[lookup[(e1, e2, e3)]] += wc12 * c3
    return raw


def exact_r2_minus_R2_mul(q1_raw, R2_q: F, orbits, lookup, M):
    out = [F(0)] * M
    for idx, val in enumerate(q1_raw):
        if val == 0:
            continue
        perms = orbits[idx]
        c_mono = val / len(perms)
        for e1, e2, e3 in perms:
            out[idx] -= R2_q * c_mono
            out[lookup[(e1 + 2, e2, e3)]] += c_mono
            out[lookup[(e1, e2 + 2, e3)]] += c_mono
            out[lookup[(e1, e2, e3 + 2)]] += c_mono
    return out


def exact_ldlt_pd(M, label):
    n = len(M)
    check(n > 0, f"Empty PSD block {label}")
    for i in range(n):
        check(len(M[i]) == n, f"Non-square PSD block {label}")
        for j in range(n):
            check(M[i][j] == M[j][i], f"Asymmetry in {label} at ({i},{j})")
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        check(s > 0, f"Non-positive LDL^T pivot in {label}[{j}]: {float(s):.3e}")
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    for i in range(n):
        for j in range(i + 1):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(j + 1))
            check(rec == M[i][j], f"LDL^T reconstruction mismatch in {label} at ({i},{j})")
    return n, min(float(v) for v in D)


def exact_arctan_bounds(inv_x: int, n_pairs: int):
    s = F(0)
    for k in range(2 * n_pairs):
        s += F((-1) ** k, (2 * k + 1) * (inv_x ** (2 * k + 1)))
    lo = s
    hi = s + F(1, (4 * n_pairs + 1) * (inv_x ** (4 * n_pairs + 1)))
    check(lo < hi, "arctan bracket inverted")
    return lo, hi


def derive_exact_pi_lo():
    a5_lo, _ = exact_arctan_bounds(5, 16)
    _, a239_hi = exact_arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    check(pi_lo > F(314159265358979, 10 ** 14), "Machin pi_lo sanity fail")
    return pi_lo


def parse_iv(lo_s, hi_s, label):
    lo, hi = float(lo_s), float(hi_s)
    check(math.isfinite(lo) and math.isfinite(hi), f"Non-finite interval in {label}")
    check(lo <= hi, f"Inverted interval in {label}: {lo} > {hi}")
    return F(lo), F(hi)


def verify_canonical_header(hdr_path: str, cert: dict, c_herm_q: list):
    raw_bytes = open(hdr_path, "rb").read()
    check(all(b == 10 or (32 <= b <= 126) for b in raw_bytes),
          f"Header {hdr_path} contains non-printable ASCII, CR, vertical tab, or non-ASCII bytes")
    text = raw_bytes.decode("ascii")
    check("/*" not in text, f"Forbidden C block comment /* in {hdr_path}")

    lines = text.splitlines()
    d = int(cert["d"])
    body = cert["body"]
    expected_body_id = BODY_IDS[body]
    triples = cert["triples"]

    # Build expected expanded terms dict (k1,k2,k3) -> exact_Q
    expected_terms = {}
    for idx, t in enumerate(triples):
        cq = c_herm_q[idx]
        if cq == 0:
            continue
        k = (t[0] // 2, t[1] // 2, t[2] // 2)
        for p in sorted(set([
            (k[0], k[1], k[2]), (k[0], k[2], k[1]),
            (k[1], k[0], k[2]), (k[1], k[2], k[0]),
            (k[2], k[0], k[1]), (k[2], k[1], k[0]),
        ])):
            expected_terms[p] = cq
    n_terms = len(expected_terms)

    # Strict full-file line-by-line grammar check!
    check(len(lines) == 19 + n_terms + 1, f"Unexpected header line count: {len(lines)} vs {20 + n_terms}")
    fixed_head = [
        "// AUTO-GENERATED CANONICAL TRANSLATIVE 3D CERTIFICATE HEADER",
        "#pragma once",
        "#include <cstdint>",
        "struct CertIv { double lo; double hi; };",
        "struct CertTerm { int k1; int k2; int k3; CertIv c; };",
        f"static constexpr int CERT_BODY_ID = {expected_body_id};",
        f"static constexpr int CERT_DEG_HALF = {d};",
        f"static constexpr int CERT_N_TERMS = {n_terms};",
    ]
    for i, exp in enumerate(fixed_head):
        check(lines[i] == exp, f"Header line {i+1} mismatch: got {lines[i]!r}, expected {exp!r}")

    iv_consts = {}
    iv_names = ["CERT_R2_TAIL", "CERT_R_TAIL", "CERT_H1", "CERT_H2", "CERT_SCUT", "CERT_SQRT2", "CERT_SQRT3"]
    for idx_n, nm in enumerate(iv_names):
        ln = lines[8 + idx_n]
        m = re.fullmatch(rf"static constexpr CertIv {nm} = {IV_RE};", ln)
        check(m is not None, f"Header line {9+idx_n} failed canonical grammar for {nm}: {ln!r}")
        iv_consts[nm] = parse_iv(m.group(1), m.group(2), nm)

    # Exact geometry outward-rounding checks (all strictly positive lower endpoints required!)
    geom = cert["geom"]
    R2_q = F(geom["R2_q"])
    check(R2_q > 0, f"R2_q must be positive: {R2_q}")
    for nm in iv_names:
        lo_v, hi_v = iv_consts[nm]
        check(0 < lo_v <= hi_v, f"{nm} must have strictly positive ordered endpoints: [{lo_v}, {hi_v}]")

    check(iv_consts["CERT_R2_TAIL"][0] <= R2_q <= iv_consts["CERT_R2_TAIL"][1], "CERT_R2_TAIL enclosure fail")
    check(iv_consts["CERT_R_TAIL"][0] ** 2 <= R2_q <= iv_consts["CERT_R_TAIL"][1] ** 2, "CERT_R_TAIL enclosure fail")
    check(iv_consts["CERT_SQRT2"][0] ** 2 <= 2 <= iv_consts["CERT_SQRT2"][1] ** 2, "CERT_SQRT2 enclosure fail")
    check(iv_consts["CERT_SQRT3"][0] ** 2 <= 3 <= iv_consts["CERT_SQRT3"][1] ** 2, "CERT_SQRT3 enclosure fail")

    if body == "cuboctahedron":
        qp = F(geom["q_param"])
        check(qp > 0, "Cuboctahedron q_param must be positive")
        check(iv_consts["CERT_H1"][0] <= qp <= iv_consts["CERT_H1"][1], "CERT_H1 enclosure fail")
        check(iv_consts["CERT_H2"][0] <= 2 * qp <= iv_consts["CERT_H2"][1], "CERT_H2 enclosure fail")
        check(iv_consts["CERT_SCUT"][0] <= 2 * qp <= iv_consts["CERT_SCUT"][1], "CERT_SCUT enclosure fail")
    elif body == "octahedron":
        rp = F(geom["R_poly_q"])
        check(rp > 0, "Octahedron R_poly_q must be positive")
        check(iv_consts["CERT_H1"][0] <= rp <= iv_consts["CERT_H1"][1], "CERT_H1 enclosure fail")
        check(iv_consts["CERT_H2"][0] <= rp <= iv_consts["CERT_H2"][1], "CERT_H2 enclosure fail")
        check(iv_consts["CERT_SCUT"][0] >= iv_consts["CERT_H1"][0], "CERT_SCUT < CERT_H1")
        check(iv_consts["CERT_SCUT"][0] <= F(105, 100) * rp <= iv_consts["CERT_SCUT"][1], "CERT_SCUT enclosure fail")
    elif body == "truncated_cube":
        qp = F(geom["q_param"])
        check(qp > 0, "Truncated cube q_param must be positive")
        check(iv_consts["CERT_H1"][0] <= qp <= iv_consts["CERT_H1"][1], "CERT_H1 enclosure fail")
        check(iv_consts["CERT_H2"][0] > qp and iv_consts["CERT_H2"][1] > qp, "CERT_H2 must exceed q_param")
        check((iv_consts["CERT_H2"][0] / qp - 1) ** 2 <= 2, "CERT_H2 lo exceeds (1+sqrt(2))*q")
        check((iv_consts["CERT_H2"][1] / qp - 1) ** 2 >= 2, "CERT_H2 hi below (1+sqrt(2))*q")
        check(iv_consts["CERT_SCUT"][0] == iv_consts["CERT_H2"][0] and iv_consts["CERT_SCUT"][1] == iv_consts["CERT_H2"][1],
              "CERT_SCUT mismatch with CERT_H2 for truncated_cube")

    # Exact dyadic recurrence arrays
    D = [exact_dyadic_scale(2 * k) for k in range(d + 1)]
    exp_rec = {
        "CERT_REC_ALPHA": [F(8, D[1])] + [F(8 * D[k], D[k + 1]) for k in range(1, d)],
        "CERT_REC_BETA":  [F(2, D[1])] + [F((8 * k + 2) * D[k], D[k + 1]) for k in range(1, d)],
        "CERT_REC_GAMMA": [F(0)] + [F(8 * k * (2 * k - 1) * D[k - 1], D[k + 1]) for k in range(1, d)],
    }
    for idx_r, rname in enumerate(["CERT_REC_ALPHA", "CERT_REC_BETA", "CERT_REC_GAMMA"]):
        ln = lines[15 + idx_r]
        m = re.fullmatch(rf"static constexpr double {rname}\[{d}\] = \{{([^}}]+)\}};", ln)
        check(m is not None, f"Header line {16+idx_r} failed grammar for {rname}")
        vals = [s.strip() for s in m.group(1).split(",")]
        check(len(vals) == d, f"{rname} length mismatch")
        for k, vs in enumerate(vals):
            check(re.fullmatch(NUM_RE, vs) is not None, f"Bad number in {rname}[{k}]: {vs!r}")
            check(F(float(vs)) == exp_rec[rname][k], f"Exact dyadic mismatch in {rname}[{k}]")

    check(lines[18] == f"static constexpr CertTerm CERT_TERMS[{n_terms}] = {{", "CERT_TERMS opener mismatch")
    sorted_expected_keys = sorted(expected_terms.keys())
    seen = {}
    term_re = re.compile(rf"  \{{({IDX_RE}), ({IDX_RE}), ({IDX_RE}), {IV_RE}\}},")
    for idx_t in range(n_terms):
        ln = lines[19 + idx_t]
        m = term_re.fullmatch(ln)
        check(m is not None, f"Term line {20+idx_t} failed canonical decimal grammar: {ln!r}")
        key = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        check(key == sorted_expected_keys[idx_t], f"Term order/key mismatch at {idx_t}: got {key}, expected {sorted_expected_keys[idx_t]}")
        check(key in expected_terms and key not in seen, f"Unexpected or duplicate term key {key}")
        lo_q, hi_q = parse_iv(m.group(4), m.group(5), f"CERT_TERMS[{idx_t}]")
        ex_q = expected_terms[key]
        check(lo_q <= ex_q <= hi_q, f"Outward enclosure fail at term {key}: {ex_q} not in [{lo_q}, {hi_q}]")
        seen[key] = True
    check(len(seen) == n_terms, "Missing terms in header")
    check(lines[19 + n_terms] == "};", "Missing closing }; in header")

    # Canonical byte-for-byte regeneration parity against gen_translative_headers.py
    here = os.path.dirname(os.path.abspath(__file__))
    if here not in sys.path:
        sys.path.insert(0, here)
    import gen_translative_headers as gth
    canonical_text, _, _, _, _ = gth.render_header_text(cert)
    check(raw_bytes == canonical_text.encode("ascii"),
          f"Header {hdr_path} is not byte-for-byte identical to canonical regeneration from JSON")
    return n_terms


def qsqrt2_mul(u, v):
    return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def qsqrt2_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def qsqrt2_scale(c: F, u):
    return (c * u[0], c * u[1])


def qsqrt2_is_neg(u) -> bool:
    """Exact sign test: a + b*sqrt(2) < 0 in R for exact rationals a, b."""
    a, b = u
    if a < 0:
        return b <= 0 or (2 * b * b < a * a)
    if a == 0:
        return b < 0
    return b < 0 and (a * a < 2 * b * b)


def eval_exact_poly_qsqrt2(g_tilde_raw, orbits, z_qs2):
    """Exact evaluation of P(z) in Q(sqrt(2)) for points z = (z1, z2, z3) with z_i = (a_i, b_i) = a_i + b_i*sqrt(2)."""
    max_e = max(max(p) for orb in orbits for p in orb)
    pows = []
    for z in z_qs2:
        row = [(F(1), F(0))]
        for _ in range(max_e):
            row.append(qsqrt2_mul(row[-1], z))
        pows.append(row)
    p1, p2, p3 = pows
    tot = (F(0), F(0))
    for idx, val in enumerate(g_tilde_raw):
        if val == 0:
            continue
        perms = orbits[idx]
        c_m = val / len(perms)
        for e1, e2, e3 in perms:
            term = qsqrt2_mul(qsqrt2_mul(p1[e1], p2[e2]), p3[e3])
            tot = qsqrt2_add(tot, qsqrt2_scale(c_m, term))
    return tot


def eval_exact_poly_at(g_tilde_raw, orbits, z_q):
    z1, z2, z3 = z_q
    max_e = max(max(p) for orb in orbits for p in orb)
    p1 = [z1 ** k for k in range(max_e + 1)]
    p2 = [z2 ** k for k in range(max_e + 1)]
    p3 = [z3 ** k for k in range(max_e + 1)]
    tot = F(0)
    for idx, val in enumerate(g_tilde_raw):
        if val == 0:
            continue
        perms = orbits[idx]
        c_m = val / len(perms)
        for e1, e2, e3 in perms:
            tot += c_m * p1[e1] * p2[e2] * p3[e3]
    return tot


def verify_certificate(json_path: str, hdr_path: str):
    cert = load_json_no_duplicate_keys(json_path)
    body = cert["body"]
    check(body in BODY_IDS, f"Unknown body: {body}")
    check(isinstance(cert.get("d"), int) and not isinstance(cert.get("d"), bool), "JSON d must be an integer")
    check(isinstance(cert.get("deg"), int) and not isinstance(cert.get("deg"), bool), "JSON deg must be an integer")
    check(isinstance(cert.get("DEN"), int) and not isinstance(cert.get("DEN"), bool), "JSON DEN must be an integer")
    d = cert["d"]
    deg = cert["deg"]
    DEN = cert["DEN"]
    check(d == EXPECTED_RELEASE_D, f"Release pin mismatch: d={d} != {EXPECTED_RELEASE_D}")
    check(deg == 2 * d == EXPECTED_RELEASE_DEG, f"Release pin mismatch: deg={deg} != {EXPECTED_RELEASE_DEG}")
    check(DEN == EXPECTED_RELEASE_DEN, f"Release pin mismatch: DEN={DEN} != {EXPECTED_RELEASE_DEN}")

    jm = CANON_JSON_RE.fullmatch(os.path.basename(json_path))
    if jm:
        check(jm.group(1) == body and int(jm.group(2)) == d,
              f"JSON filename {os.path.basename(json_path)!r} does not match body={body!r}, d={d}")
    hm = CANON_HDR_RE.fullmatch(os.path.basename(hdr_path))
    if hm:
        check(hm.group(1) == body and int(hm.group(2)) == d,
              f"Header filename {os.path.basename(hdr_path)!r} does not match body={body!r}, d={d}")

    alg = build_oh_exact_algebra(d)
    M = alg["M"]
    check(len(cert["triples"]) == M, f"Triples count mismatch: {len(cert['triples'])} vs {M}")
    for i, t in enumerate(cert["triples"]):
        check(tuple(t) == alg["triples"][i], f"Triple order mismatch at {i}")

    W_q = {nm: [[F(v, DEN) for v in row] for row in cert["W_int"][nm]] for nm in IRREP_NAMES}
    S1_q = {nm: [[F(v, DEN) for v in row] for row in cert["S1_int"][nm]] for nm in IRREP_NAMES}
    S2_q = {nm: [[F(pair[0], pair[1]) for pair in row] for row in cert["S2_rat"][nm]] for nm in IRREP_NAMES}

    # [Gate 1/7] Strict Full-File Canonical ASCII Header Grammar + Outward Enclosures (fail-fast!)
    c_herm_q = [F(s) for s in cert["c_even_herm_Q"]]
    check(len(c_herm_q) == M, "c_even_herm_Q length mismatch")
    n_terms = verify_canonical_header(hdr_path, cert, c_herm_q)
    print(f"  [1/7 PASS] Strict canonical ASCII header grammar + outward enclosures ({n_terms} terms + 10 constants)", flush=True)

    # [Gate 2/7] Exact-Q LDL^T > 0 across ALL 30 blocks
    total_pivots = 0
    min_piv = {"W": 1e30, "S1": 1e30, "S2": 1e30}
    for grp, mats in (("W", W_q), ("S1", S1_q), ("S2", S2_q)):
        for nm in IRREP_NAMES:
            n_p, mp = exact_ldlt_pd(mats[nm], f"{grp}[{nm}]")
            total_pivots += n_p
            min_piv[grp] = min(min_piv[grp], mp)
    print(f"  [2/7 PASS] Exact-Q LDL^T > 0: 30/30 blocks, {total_pivots}/{total_pivots} pivots > 0 "
          f"(min W={min_piv['W']:.2e}, S1={min_piv['S1']:.2e}, S2={min_piv['S2']:.2e})", flush=True)

    # [Gate 3/7] Independent Exact-Q Hermite-Fourier Reconstruction
    g_tilde_raw = eval_gram_to_monomials(alg["blocks_d"], W_q, alg["lookup"], M, alg["P_ft"])
    g_hat_raw = eval_gram_to_monomials(alg["blocks_d"], W_q, alg["lookup"], M, alg["P_prod"])
    json_gtilde = [F(s) for s in cert["g_tilde_raw_Q"]]
    check(len(json_gtilde) == M, "g_tilde_raw_Q length mismatch")
    for i in range(M):
        check(g_tilde_raw[i] == json_gtilde[i], f"g_tilde_raw_Q mismatch at {i}")
    f0_q, g0_q = g_tilde_raw[0], g_hat_raw[0]
    check(f0_q == F(cert["f0_Q"]) and g0_q == F(cert["g0_Q"]), "f0_Q or g0_Q mismatch")
    check(f0_q > 0 and g0_q > 0, "f0_Q and g0_Q must be strictly positive")
    print(f"  [3/7 PASS] Exact-Q Hermite-Fourier reconstruction: {M}/{M} monomials bit-for-bit exact (zero pi!)", flush=True)

    # [Gate 4/7] Exact-Q Tail-SOS Polynomial Identity == 0
    geom = cert["geom"]
    R2_q = F(geom["R2_q"])
    q1_raw = eval_gram_to_monomials(alg["blocks_dm1"], S1_q, alg["lookup"], M, alg["P_prod"])
    s_q1_raw = exact_r2_minus_R2_mul(q1_raw, R2_q, alg["orbits"], alg["lookup"], M)
    q2_raw = eval_gram_to_monomials(alg["blocks_d"], S2_q, alg["lookup"], M, alg["P_prod"])
    for i in range(M):
        check(g_tilde_raw[i] + s_q1_raw[i] + q2_raw[i] == 0, f"Tail-SOS identity non-zero at monomial {i}")
    print(f"  [4/7 PASS] Exact-Q Tail-SOS identity: P(z) + (||z||^2 - {R2_q})*q1(z) + q2(z) == 0 ({M}/{M} exact)", flush=True)

    # [Gate 5/7] Exact Even-Hermite Basis Round-Trip
    p_polys = [exact_even_hermite_p_poly(k) for k in range(d + 1)]
    recon_raw = [F(0)] * M
    for idx, ch in enumerate(c_herm_q):
        if ch == 0:
            continue
        for e1, e2, e3 in alg["orbits"][idx]:
            p1, p2, p3 = p_polys[e1 // 2], p_polys[e2 // 2], p_polys[e3 // 2]
            for j1, a1 in enumerate(p1):
                if a1 == 0:
                    continue
                va1 = ch * a1
                for j2, a2 in enumerate(p2):
                    if a2 == 0:
                        continue
                    va12 = va1 * a2
                    for j3, a3 in enumerate(p3):
                        if a3 == 0:
                            continue
                        recon_raw[alg["lookup"][(2 * j1, 2 * j2, 2 * j3)]] += va12 * a3
    for i in range(M):
        check(recon_raw[i] == g_tilde_raw[i], f"Even-Hermite round-trip mismatch at {i}")
    print(f"  [5/7 PASS] Exact-Q even-Hermite basis round-trip: {M}/{M} monomials bit-for-bit exact", flush=True)

    # [Gate 6/7] Machin pi^(3/2), exact volumes, exact R_tail^2 > R_poly^2, exact positive ceilings
    pi_lo_q = derive_exact_pi_lo()
    pi32_lo_q = F(cert["pi32_lo_Q"])
    check(pi_lo_q > 0 and pi32_lo_q > 0 and pi32_lo_q * pi32_lo_q < pi_lo_q ** 3, "Machin pi^(3/2) lower bound fail")
    s2_lo_q, s2_hi_q = F(cert["s2_lo_Q"]), F(cert["s2_hi_Q"])
    check(0 < s2_lo_q < s2_hi_q and s2_lo_q ** 2 < 2 < s2_hi_q ** 2,
          f"Invalid positive sqrt(2) bracket: [{s2_lo_q}, {s2_hi_q}]")

    ratio_q = f0_q / g0_q
    check(ratio_q > 0, "f0_Q / g0_Q must be strictly positive")
    if body == "cuboctahedron":
        qp = F(geom["q_param"])
        check(qp > 0, "Cuboctahedron q_param must be positive")
        tmult = F(geom["tail_mult"])
        check(tmult == F(201, 200), f"Cuboctahedron tail_mult mismatch: {tmult}")
        check(R2_q == 2 * ((tmult * qp) ** 2), f"Cuboctahedron R2_q != 2*(tail_mult*q)^2: {R2_q}")
        check(R2_q > 2 * qp * qp, "Cuboctahedron R2_q <= R_poly^2")
        vol_q = F(5, 6) * (qp ** 3)
        check(vol_q > 0 and vol_q == F(geom["vol_K_in_z_q"]), "Cuboctahedron volume mismatch")
        bound_q = vol_q * ratio_q / pi32_lo_q
        tet_q = F(2, 5) * bound_q
        check(0 < tet_q < 1, f"Invalid tetrahedron density bound: {tet_q}")
        check(tet_q == F(cert["tetrahedron_bound_hi_Q"]), "Tetrahedron 2/5 bound mismatch")
        check(CEIL9_RE.fullmatch(str(cert["tetrahedron_bound_ceil_9"])) is not None,
              f"Bad 9-digit format for tetrahedron_bound_ceil_9: {cert['tetrahedron_bound_ceil_9']!r}")
        tet_ceil = F(cert["tetrahedron_bound_ceil_9"])
        check(tet_ceil == F(math.ceil(tet_q * 10**9), 10**9) and tet_ceil < F(368, 1000),
              f"Incorrect tetrahedron nine-digit ceiling: {tet_ceil} vs {float(tet_q)}")
        check(str(cert["tetrahedron_bound_ceil_9"]) == EXPECTED_RELEASE_CEILS["cuboctahedron"][1],
              f"Pinned tetrahedron target mismatch: {cert['tetrahedron_bound_ceil_9']}")
    elif body == "octahedron":
        rp = F(geom["R_poly_q"])
        check(rp > 0, "Octahedron R_poly_q must be positive")
        tmult = F(geom["tail_mult"])
        check(tmult == F(201, 200), f"Octahedron tail_mult mismatch: {tmult}")
        check(R2_q == (tmult * rp) ** 2, f"Octahedron R2_q != (tail_mult*R_poly)^2: {R2_q}")
        check(R2_q > rp * rp, "Octahedron R2_q <= R_poly^2")
        vol_q = F(1, 6) * (rp ** 3)
        check(vol_q > 0 and vol_q == F(geom["vol_K_in_z_q"]), "Octahedron volume mismatch")
        bound_q = vol_q * ratio_q / pi32_lo_q
    elif body == "truncated_cube":
        qp = F(geom["q_param"])
        check(qp > 0, "Truncated cube q_param must be positive")
        lhs = 5 * qp * qp - R2_q
        check(lhs > 0 and lhs * lhs < 8 * (qp ** 4), "Truncated cube R2_q <= R_poly^2")
        vol_fac = F(7, 3) * (qp ** 3)
        check(vol_fac > 0 and vol_fac == F(geom["vol_K_factor_q"]), "Truncated cube volume factor mismatch")
        check(s2_hi_q > 1, "s2_hi_Q must exceed 1")
        bound_q = vol_fac * (s2_hi_q - 1) * ratio_q / pi32_lo_q

    check(0 < bound_q < 1, f"Invalid density bound (must lie in (0,1)): {bound_q}")
    check(bound_q == F(cert["bound_hi_Q"]), "bound_hi_Q exact match fail")
    check(CEIL9_RE.fullmatch(str(cert["bound_ceil_9"])) is not None,
          f"Bad 9-digit format for bound_ceil_9: {cert['bound_ceil_9']!r}")
    ceil_q = F(cert["bound_ceil_9"])
    check(ceil_q == F(math.ceil(bound_q * 10**9), 10**9),
          f"Incorrect nine-digit ceiling: {ceil_q} vs exact ceil of {float(bound_q)}")
    check(str(cert["bound_ceil_9"]) == EXPECTED_RELEASE_CEILS[body][0],
          f"Pinned release ceiling mismatch for {body}: {cert['bound_ceil_9']} != {EXPECTED_RELEASE_CEILS[body][0]}")
    extra_tet = f" (Tetrahedron 2/5 ceil={cert['tetrahedron_bound_ceil_9']})" if body == "cuboctahedron" else ""
    print(f"  [6/7 PASS] Exact Machin pi^(3/2) + volume + bound: ceil_9={cert['bound_ceil_9']}{extra_tet}", flush=True)

    # [Gate 7/7] Exact-Q / Exact-Q(sqrt(2)) Critical Contact-Point Regression Gate
    if body == "cuboctahedron":
        qp = F(geom["q_param"])
        crit_pts = [
            ("square_center", (qp, F(0), F(0))),
            ("triangle_center_hoylman_3", (F(2, 3) * qp, F(2, 3) * qp, F(2, 3) * qp)),
            ("vertex", (qp, qp, F(0))),
            ("sq_tri_edge_mid", (qp, F(1, 2) * qp, F(1, 2) * qp)),
            ("hoylman_contact_1", (qp, F(1, 6) * qp, F(1, 6) * qp)),
            ("hoylman_contact_2", (F(5, 6) * qp, F(5, 6) * qp, F(1, 3) * qp)),
            ("square_face_sample", (qp, F(1, 3) * qp, F(0))),
        ]
        for lbl, pt in crit_pts:
            val_q = eval_exact_poly_at(g_tilde_raw, alg["orbits"], pt)
            check(val_q < 0, f"Exact-Q polynomial NOT negative at critical point {lbl}: {float(val_q):+.3e}")
        n_crit = len(crit_pts)
    elif body == "octahedron":
        rp = F(geom["R_poly_q"])
        crit_pts = [
            ("vertex", (rp, F(0), F(0))),
            ("edge_mid", (F(1, 2) * rp, F(1, 2) * rp, F(0))),
            ("face_center_minkowski_3", (F(1, 3) * rp, F(1, 3) * rp, F(1, 3) * rp)),
            ("minkowski_contact_1", (F(1, 2) * rp, F(1, 3) * rp, F(1, 6) * rp)),
            ("minkowski_contact_2", (F(2, 3) * rp, F(1, 6) * rp, F(1, 6) * rp)),
            ("face_interior_sample", (F(2, 5) * rp, F(2, 5) * rp, F(1, 5) * rp)),
        ]
        for lbl, pt in crit_pts:
            val_q = eval_exact_poly_at(g_tilde_raw, alg["orbits"], pt)
            check(val_q < 0, f"Exact-Q polynomial NOT negative at critical point {lbl}: {float(val_q):+.3e}")
        n_crit = len(crit_pts)
    else:
        qp = F(geom["q_param"])
        # Exact algebraic boundary points in Q(sqrt(2)): (a, b) represents a + b*sqrt(2)
        crit_pts_qs2 = [
            ("octagon_center", ((qp, F(0)), (F(0), F(0)), (F(0), F(0)))),
            ("triangle_center_exact", ((F(1, 3) * qp, F(1, 3) * qp), (F(1, 3) * qp, F(1, 3) * qp), (F(1, 3) * qp, F(1, 3) * qp))),
            ("vertex_exact", ((qp, F(0)), (qp, F(0)), (-qp, qp))),
            ("oct_oct_edge_mid", ((qp, F(0)), (qp, F(0)), (F(0), F(0)))),
            ("oct_tri_edge_mid_exact", ((qp, F(0)), (F(0), F(1, 2) * qp), (F(0), F(1, 2) * qp))),
            ("octagon_face_sample", ((qp, F(0)), (F(1, 2) * qp, F(0)), (F(0), F(0)))),
        ]
        for lbl, pt in crit_pts_qs2:
            val_qs2 = eval_exact_poly_qsqrt2(g_tilde_raw, alg["orbits"], pt)
            check(qsqrt2_is_neg(val_qs2),
                  f"Exact-Q(sqrt(2)) polynomial NOT negative at critical point {lbl}: {float(val_qs2[0]) + math.sqrt(2.0) * float(val_qs2[1]):+.3e}")
        n_crit = len(crit_pts_qs2)
    print(f"  [7/7 PASS] Exact critical contact regression: {n_crit}/{n_crit} points strictly P(z) < 0", flush=True)
    print(f"[EXACT-Q VERIFY PASS] {body} (d={d}, deg={2*d}, ceil={cert['bound_ceil_9']})", flush=True)


def main():
    if len(sys.argv) != 3:
        sys.exit("Usage: verify_exact_translative.py <cert.json> <cert.h>")
    print(f"=== Exact-Q Verification: {sys.argv[1]} + {sys.argv[2]} ===", flush=True)
    verify_certificate(sys.argv[1], sys.argv[2])


if __name__ == "__main__":
    main()
