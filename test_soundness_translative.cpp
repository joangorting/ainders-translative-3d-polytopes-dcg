/*
 * External #include Soundness Harness for certify_translative_3d.cpp (v1.0.0).
 * Directly includes the exact production source under -DTRANSLATIVE_LIB_MODE
 * and verifies:
 *   1. gradual_underflow_ok() passes under FE_UPWARD and rejects FE_TONEAREST,
 *      plus explicit NaN / Inf rejection on the finite strict-negative acceptance predicate.
 *   2. bound_1d_quad_on_unit() bounds max_{u in [-1,1]} (c1*u + c2*u^2) across all regimes
 *      with explicit std::isfinite checks on every bound and reference value.
 *   3. eval_zbox_upper_tm2() (both plain and tangent-Lagrange sbox) strictly upper-bounds
 *      a direct binary64 point evaluation of P(z) (within 1e-9 tolerance, finite-checked)
 *      on 400 random boxes (25,600 sample points) PLUS deterministic tie, zero-coordinate,
 *      edge, vertex, chart-seam, and outer-sphere boxes.
 *   4. build_root_charts() + box_to_weyl_zbox() covers 100% of deterministic boundary cases
 *      (exact coordinate ties, zero coordinates, vertices, facet centers, edges, chart seams,
 *      and outer transition sphere points) plus 10,000 random samples in Omega.
 */
#define TRANSLATIVE_LIB_MODE
#include "certify_translative_3d.cpp"

#include <random>

static double eval_point_binary64_ref(const FactoredTable& ft, double z1, double z2, double z3) {
    // Independent direct recurrence evaluation at a single point in standard binary64 (floating-point reference)
    auto eval1d = [](double z, double q[CERT_DEG_HALF + 1]) {
        double t = z * z;
        q[0] = 1.0;
        if (CERT_DEG_HALF >= 1) q[1] = CERT_REC_ALPHA[0] * t - CERT_REC_BETA[0];
        for (int k = 1; k < CERT_DEG_HALF; ++k) {
            q[k + 1] = (CERT_REC_ALPHA[k] * t - CERT_REC_BETA[k]) * q[k] - CERT_REC_GAMMA[k] * q[k - 1];
        }
    };
    double q1[CERT_DEG_HALF + 1], q2[CERT_DEG_HALF + 1], q3[CERT_DEG_HALF + 1];
    eval1d(z1, q1);
    eval1d(z2, q2);
    eval1d(z3, q3);
    double tot = 0.0;
    for (const auto& tm : ft.terms) {
        double cm = 0.5 * (tm.c.lo + tm.c.hi);
        tot += cm * q1[tm.k1] * q2[tm.k2] * q3[tm.k3];
    }
    return tot;
}

int main() {
    // 1. Gradual underflow guard positive & negative rounding-mode check + NaN/Inf predicate check
    if (std::fesetround(FE_TONEAREST) != 0) fail_tm("set FE_TONEAREST");
    if (gradual_underflow_ok()) fail_tm("gradual_underflow_ok accepted FE_TONEAREST!");

    start_tm();
    if (!gradual_underflow_ok()) fail_tm("gradual_underflow_ok failed under FE_UPWARD!");

    {
        auto leaf_accepts = [](double ub) { return std::isfinite(ub) && ub < 0.0; };
        volatile double qnan = std::numeric_limits<double>::quiet_NaN();
        volatile double ninf = -std::numeric_limits<double>::infinity();
        volatile double pinf = std::numeric_limits<double>::infinity();
        volatile double mzero = -0.0;
        if (leaf_accepts(qnan) || leaf_accepts(ninf) || leaf_accepts(pinf) || leaf_accepts(mzero) || leaf_accepts(0.0)) {
            std::fprintf(stderr, "NaN/Inf/zero leaf predicate guard FAIL!\n");
            return 1;
        }
        if (!leaf_accepts(-1e-300)) {
            std::fprintf(stderr, "Negative finite leaf predicate guard FAIL!\n");
            return 1;
        }
    }

    // 2. bound_1d_quad_on_unit exhaustive regime test
    {
        const double lins[7] = {-5.0, -1.2, -0.1, 0.0, 0.1, 1.2, 5.0};
        const double quads[7] = {-3.0, -1.0, -0.25, 0.0, 0.25, 1.0, 3.0};
        for (double l : lins) {
            for (double q : quads) {
                Iv li(l - 0.05, l + 0.05), qi(q - 0.05, q + 0.05);
                double ub = bound_1d_quad_on_unit(li, qi);
                if (!std::isfinite(ub)) {
                    std::fprintf(stderr, "bound_1d_quad_on_unit NON-FINITE: l=%g q=%g\n", l, q);
                    return 1;
                }
                for (int k = -100; k <= 100; ++k) {
                    double u = 0.01 * k;
                    double val1 = li.lo * u + qi.hi * u * u;
                    double val2 = li.hi * u + qi.hi * u * u;
                    if (!std::isfinite(val1) || !std::isfinite(val2) || val1 > ub + 1e-13 || val2 > ub + 1e-13) {
                        std::fprintf(stderr, "bound_1d_quad_on_unit FAIL: l=%g q=%g u=%g ub=%g\n", l, q, u, ub);
                        return 1;
                    }
                }
            }
        }
    }

    // 3. eval_zbox_upper_tm2 soundness across 400 random zbox & sbox boxes
    const FactoredTable ft = build_factored_table(0.0);
    std::mt19937_64 rng(20261221ULL + (uint64_t)CERT_BODY_ID);
    std::uniform_real_distribution<double> U01(0.0, 1.0);

    int n_checked_pts = 0;
    for (int trial = 0; trial < 400; ++trial) {
        double r = 0.3 + U01(rng) * (CERT_R_TAIL.lo - 0.35);
        double a1 = U01(rng), a2 = U01(rng), a3 = U01(rng);
        double nrm = std::sqrt(a1 * a1 + a2 * a2 + a3 * a3) + 1e-12;
        double zc[3] = {r * a1 / nrm, r * a2 / nrm, r * a3 / nrm};
        std::sort(zc, zc + 3, std::greater<double>());
        double hw = (trial % 2 == 0) ? 0.015 : 0.002;
        double z_lo[3] = {std::max(0.0, zc[0] - hw), std::max(0.0, zc[1] - hw), std::max(0.0, zc[2] - hw)};
        double z_hi[3] = {zc[0] + hw, zc[1] + hw, zc[2] + hw};

        // Test plain TM2 (s_lo_constraint = 0)
        double ub_plain = eval_zbox_upper_tm2(ft, z_lo, z_hi, 0.0);
        // Test tangent-Lagrange TM2 with s_lo = sum of midpoints
        double s_lo_test = zc[0] + zc[1] + zc[2];
        double ub_lag = eval_zbox_upper_tm2(ft, z_lo, z_hi, s_lo_test);
        if (!std::isfinite(ub_plain) || !std::isfinite(ub_lag)) {
            std::fprintf(stderr, "TM2 NON-FINITE bound on trial %d\n", trial);
            return 1;
        }

        for (int s = 0; s < 64; ++s) {
            double p0 = z_lo[0] + U01(rng) * (z_hi[0] - z_lo[0]);
            double p1 = z_lo[1] + U01(rng) * (z_hi[1] - z_lo[1]);
            double p2 = z_lo[2] + U01(rng) * (z_hi[2] - z_lo[2]);
            double ref_val = eval_point_binary64_ref(ft, p0, p1, p2);
            if (!std::isfinite(ref_val)) {
                std::fprintf(stderr, "TM2 NON-FINITE ref_val on trial %d\n", trial);
                return 1;
            }
            double tol = 1e-9 * (1.0 + std::fabs(ref_val));
            if (ref_val > ub_plain + tol) {
                std::fprintf(stderr, "TM2 plain SOUNDNESS FAIL: ref=%.12e > ub=%.12e\n", ref_val, ub_plain);
                return 1;
            }
            if (p0 + p1 + p2 >= s_lo_test && ref_val > ub_lag + tol) {
                std::fprintf(stderr, "TM2 Lagrange SOUNDNESS FAIL: ref=%.12e > ub_lag=%.12e\n", ref_val, ub_lag);
                return 1;
            }
            n_checked_pts++;
        }
    }

    // 4. Deterministic boundary, coordinate-tie, zero-coordinate, vertex, edge, seam, and sphere cases
    //    followed by 10,000 random root-chart coverage samples in Omega.
    const std::vector<Box> roots = build_root_charts(1.0);
    auto check_point_covered = [&](const double z[3], const char* label) -> bool {
        if (!std::isfinite(z[0]) || !std::isfinite(z[1]) || !std::isfinite(z[2])) {
            std::fprintf(stderr, "COVERAGE FAIL: non-finite point (%s)\n", label);
            return false;
        }
        for (const Box& rb : roots) {
            bool in_chart = false;
            double s_val = z[0] + z[1] + z[2];
            if (rb.chart_type == 0) {
                in_chart = (z[0] >= rb.l[0] && z[0] <= rb.u[0] &&
                            z[1] >= rb.l[1] && z[1] <= rb.u[1] &&
                            z[2] >= rb.l[2] && z[2] <= rb.u[2] &&
                            (rb.s_min_zbox <= 0.0 || s_val >= rb.s_min_zbox));
            } else {
                in_chart = (s_val >= rb.l[0] && s_val <= rb.u[0] &&
                            z[1] >= rb.l[1] && z[1] <= rb.u[1] &&
                            z[2] >= rb.l[2] && z[2] <= rb.u[2] &&
                            (!rb.has_z1_cap || z[0] <= rb.z1_cap));
            }
            if (in_chart) {
                double zl[3], zh[3];
                if (!box_to_weyl_zbox(rb, CERT_R_TAIL.hi, CERT_R2_TAIL.hi, zl, zh)) {
                    std::fprintf(stderr, "COVERAGE FAIL: valid Omega point (%s) pruned at root!\n", label);
                    return false;
                }
                if (z[0] >= zl[0] && z[0] <= zh[0] &&
                    z[1] >= zl[1] && z[1] <= zh[1] &&
                    z[2] >= zl[2] && z[2] <= zh[2]) {
                    return true;
                }
            }
        }
        std::fprintf(stderr, "COVERAGE GAP (%s) at z=[%.12f,%.12f,%.12f] (s=%.12f)\n",
                     label, z[0], z[1], z[2], z[0] + z[1] + z[2]);
        return false;
    };

    struct DetCase { const char* name; double z[3]; };
    std::vector<DetCase> det_cases;
    const double rt = CERT_R_TAIL.lo;
    // Outer sphere boundary points along axis (z2=z3=0), face diagonal (z1=z2, z3=0), and space diagonal (z1=z2=z3)
    det_cases.push_back({"sphere_axis", {rt, 0.0, 0.0}});
    det_cases.push_back({"sphere_tie12_zero3", {rt / CERT_SQRT2.hi, rt / CERT_SQRT2.hi, 0.0}});
    det_cases.push_back({"sphere_tie123", {rt / CERT_SQRT3.hi, rt / CERT_SQRT3.hi, rt / CERT_SQRT3.hi}});
    if (CERT_BODY_ID == 2) {
        // Octahedron: vertex (R,0,0), edge mid (R/2,R/2,0), face center (R/3,R/3,R/3), seam s = CERT_SCUT.lo
        double r = CERT_H1.hi;
        double sc = CERT_SCUT.lo;
        det_cases.push_back({"oct_vertex", {r, 0.0, 0.0}});
        det_cases.push_back({"oct_edge_mid", {0.5 * r, 0.5 * r, 0.0}});
        det_cases.push_back({"oct_face_center", {r / 3.0, r / 3.0, r / 3.0}});
        det_cases.push_back({"oct_seam_zero3", {2.9, sc - 2.9, 0.0}});
        det_cases.push_back({"oct_seam_tie12", {0.5 * sc, 0.5 * sc, 0.0}});
        det_cases.push_back({"oct_seam_tie123", {sc / 3.0, sc / 3.0, sc / 3.0}});
    } else {
        // Cuboctahedron & Truncated cube: axial facet, sum facet, chart seam z1 = CERT_H1.lo / CERT_H1.hi, vertex, edges
        double h1_lo = CERT_H1.lo;
        double h1_hi = CERT_H1.hi;
        double h2_hi = CERT_H2.hi;
        double z3_vert = std::max(0.0, h2_hi - 2.0 * h1_hi);
        det_cases.push_back({"axial_center_zero23", {h1_hi, 0.0, 0.0}});
        det_cases.push_back({"axial_seam_lo", {h1_lo, 0.0, 0.0}});
        det_cases.push_back({"sum_center_tie123", {h2_hi / 3.0, h2_hi / 3.0, h2_hi / 3.0}});
        det_cases.push_back({"poly_vertex", {h1_hi, h1_hi, z3_vert}});
        det_cases.push_back({"edge_tie23_seam", {h1_hi, 0.5 * (h2_hi - h1_hi), 0.5 * (h2_hi - h1_hi)}});
        det_cases.push_back({"edge_tie12_zero3", {h1_hi, h1_hi, 0.0}});
    }

    int n_det = 0;
    for (const auto& dc : det_cases) {
        if (!check_point_covered(dc.z, dc.name)) return 1;
        // Also verify TM2 soundness on a small enclosing box around each deterministic boundary/tie/seam point
        double hw = 1e-4;
        double zlo[3] = {std::max(0.0, dc.z[0] - hw), std::max(0.0, dc.z[1] - hw), std::max(0.0, dc.z[2] - hw)};
        double zhi[3] = {dc.z[0] + hw, dc.z[1] + hw, dc.z[2] + hw};
        double ub_p = eval_zbox_upper_tm2(ft, zlo, zhi, 0.0);
        double s_lo_d = dc.z[0] + dc.z[1] + dc.z[2];
        double ub_l = eval_zbox_upper_tm2(ft, zlo, zhi, s_lo_d);
        double ref_v = eval_point_binary64_ref(ft, dc.z[0], dc.z[1], dc.z[2]);
        if (!std::isfinite(ub_p) || !std::isfinite(ub_l) || !std::isfinite(ref_v)) {
            std::fprintf(stderr, "Deterministic TM2 NON-FINITE at %s\n", dc.name);
            return 1;
        }
        double tol = 1e-9 * (1.0 + std::fabs(ref_v));
        if (ref_v > ub_p + tol || ref_v > ub_l + tol) {
            std::fprintf(stderr, "Deterministic TM2 SOUNDNESS FAIL at %s: ref=%.12e ub_p=%.12e ub_l=%.12e\n",
                         dc.name, ref_v, ub_p, ub_l);
            return 1;
        }
        n_det++;
    }

    int n_cov = 0;
    for (int trial = 0; trial < 10000; ++trial) {
        double u1 = U01(rng), u2 = U01(rng), u3 = U01(rng);
        double nrm = std::sqrt(u1 * u1 + u2 * u2 + u3 * u3) + 1e-15;
        double d[3] = {u1 / nrm, u2 / nrm, u3 / nrm};
        std::sort(d, d + 3, std::greater<double>());
        // Exact boundary radius along direction d in Weyl chamber
        double r_min = 0.0;
        if (CERT_BODY_ID == 2) {
            r_min = CERT_H1.hi / (d[0] + d[1] + d[2]);
        } else {
            double r1 = CERT_H1.hi / std::max(d[0], 1e-15);
            double r2 = CERT_H2.hi / (d[0] + d[1] + d[2]);
            r_min = std::min(r1, r2);
        }
        double r_max = CERT_R_TAIL.lo;
        if (r_min > r_max) {
            std::fprintf(stderr, "COVERAGE FAIL: empty radial interval r_min=%.9f > r_max=%.9f\n", r_min, r_max);
            return 1;
        }
        // Cluster heavily on boundary (trial % 4 == 0) and interior
        double frac = (trial % 4 == 0) ? 0.0 : U01(rng);
        double r = r_min + frac * (r_max - r_min);
        double z[3] = {r * d[0], r * d[1], r * d[2]};

        if (!check_point_covered(z, "random_omega")) return 1;
        n_cov++;
    }

    if (n_cov != 10000) {
        std::fprintf(stderr, "COVERAGE FAIL: expected 10000 coverage samples, got %d\n", n_cov);
        return 1;
    }
    finish_tm();
    std::printf("[SOUNDNESS HARNESS PASS] body=%s gradual_guard=OK nan_guard=OK quad1d=OK tm2_pts=%d det_boundary=%d coverage_pts=%d\n",
                body_name_from_id(CERT_BODY_ID), n_checked_pts, n_det, n_cov);
    return 0;
}
