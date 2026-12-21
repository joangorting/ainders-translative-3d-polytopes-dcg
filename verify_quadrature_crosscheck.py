#!/usr/bin/env python3
"""
Independent 3D Gauss-Hermite Quadrature Cross-Check for 3D Translative O_h Certificates.

Independently evaluates the continuous 3D inverse Fourier integral:
  f(x) = int_{R^3} g(u) exp(-pi ||u||^2) exp(2*pi*i * x.u) du
directly via real-axis tensor-product Gauss-Hermite quadrature of order Q = 2*d + 24 (= 54 for d=15,
54^3 = 157,464 nodes) WITHOUT using the analytical Fourier product formula F_{a,b}(z) or the
even-Hermite conversion!

Compares the numerically integrated f(x) against P_certified(sqrt(pi)*x) * exp(-pi ||x||^2)
evaluated directly from c_even_herm_Q at critical vertices, facet centers, edge midpoints,
optimal lattice contact points, and generic Weyl-chamber points!
"""
import fractions
import json
import math
import sys
import numpy as np
from numpy.polynomial.hermite import hermgauss

if not __debug__:
    raise SystemExit("Run without -O / -OO")

F = fractions.Fraction
IRREP_NAMES = ["A1g", "A2g", "Eg", "A2u", "A1u", "Eu", "T1u", "T2u", "T2g", "T1g"]


def check(cond, msg):
    if not cond:
        raise SystemExit(f"QUADRATURE CROSS-CHECK FAIL: {msg}")


def exact_dyadic_scale(n: int) -> int:
    val = (1 << n) * math.factorial(n)
    return 1 << ((val.bit_length() - 1) // 2)


def eval_scaled_hermite_1d(max_n: int, w: np.ndarray) -> np.ndarray:
    """Evaluate tilde_phi_n(w) = H_n(w) / D_n for n=0..max_n."""
    w = np.asarray(w, dtype=np.float64)
    H = np.empty((max_n + 1, w.shape[0]), dtype=np.float64)
    H[0] = 1.0
    if max_n >= 1:
        H[1] = 2.0 * w
    for n in range(1, max_n):
        H[n + 1] = 2.0 * w * H[n] - 2.0 * n * H[n - 1]
    out = np.empty_like(H)
    for n in range(max_n + 1):
        out[n] = H[n] / float(exact_dyadic_scale(n))
    return out


def eval_even_hermite_q(d: int, z: float) -> np.ndarray:
    """Evaluate q_k(z^2) = H_{2k}(sqrt(2)*z) / D_{2k} for k=0..d."""
    t = z * z
    D = [float(exact_dyadic_scale(2 * k)) for k in range(d + 1)]
    q = np.empty(d + 1, dtype=np.float64)
    q[0] = 1.0
    if d >= 1:
        q[1] = (8.0 * t - 2.0) / D[1]
    for k in range(1, d):
        sc = D[k] / D[k + 1]
        sc2 = D[k - 1] / D[k + 1]
        q[k + 1] = (8.0 * sc * t - (8 * k + 2) * sc) * q[k] - 8 * k * (2 * k - 1) * sc2 * q[k - 1]
    return q


def build_blocks_d(d: int):
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    if here not in sys.path:
        sys.path.insert(0, here)
    import verify_exact_translative as vex
    return vex.build_oh_exact_algebra(d)


def eval_g_hat_from_W_on_grid(W_f, blocks_d, nodes_w):
    """
    Evaluate g(w) = sum_pi sum_{r,s} W_pi[r,s] sum_i c_i v_{r,i}(w) v_{s,i}(w)
    on the 3D tensor grid (nodes_w, nodes_w, nodes_w) of shape (Q, Q, Q).
    """
    Q = len(nodes_w)
    d = max(abc[0] + abc[1] + abc[2] for entries in blocks_d.values() for _, vs in entries for comp in vs for _, abc in comp)
    Phi = eval_scaled_hermite_1d(d, nodes_w)  # (d+1, Q)

    def comp_weights(t1, t2):
        if t1 == "1":
            return None
        if t1 == "Esym" and t2 == "Esym":
            return (1.0, 1.0 / 3.0)
        if t1 == "Eanti" and t2 == "Eanti":
            return (1.0, 3.0)
        return (1.0, 1.0)

    # Direct vectorized 3D tensor contraction on the Q^3 = 54^3 (157,464-node) grid.
    G = np.zeros((Q, Q, Q), dtype=np.float64)
    for name in IRREP_NAMES:
        entries = blocks_d[name]
        m = len(entries)
        W = W_f[name]
        # Evaluate V[r, i, q1, q2, q3]
        dim = len(entries[0][1])
        # Separate types for E_g / E_u exact weights:
        # For E: sym uses (1, 1/sqrt(3)), anti uses (1, sqrt(3))!
        V = np.zeros((m, dim, Q, Q, Q), dtype=np.float64)
        for r, (tr, vr) in enumerate(entries):
            for i in range(dim):
                scale_i = 1.0
                if tr == "Esym" and i == 1:
                    scale_i = 1.0 / math.sqrt(3.0)
                elif tr == "Eanti" and i == 1:
                    scale_i = math.sqrt(3.0)
                acc = np.zeros((Q, Q, Q), dtype=np.float64)
                for cf, (a, b, c) in vr[i]:
                    acc += float(cf) * scale_i * (Phi[a][:, None, None] * Phi[b][None, :, None] * Phi[c][None, None, :])
                V[r, i] = acc
        # Contract: sum_{r,s,i} W[r,s] V[r,i] V[s,i]
        # Reshape V to (m, dim * Q^3) -> WV = W @ V_flat -> sum_r V_flat[r] * WV[r]
        Vf = V.reshape(m, dim * Q * Q * Q)
        WVf = W @ Vf
        contrib = np.sum(Vf * WVf, axis=0).reshape(dim, Q, Q, Q)
        G += np.sum(contrib, axis=0)
    return G


def run_crosscheck(json_path: str):
    with open(json_path, encoding="utf-8") as fp:
        cert = json.load(fp)
    body = cert["body"]
    d = int(cert["d"])
    DEN = float(cert["DEN"])
    alg = build_blocks_d(d)
    W_f = {nm: np.array(cert["W_int"][nm], dtype=np.float64) / DEN for nm in IRREP_NAMES}
    c_herm_f = [float(F(s)) for s in cert["c_even_herm_Q"]]

    # Gauss-Hermite quadrature of order Q = 2*d + 24 (= 54 for d=15, 157,464 nodes, machine precision even at z=3.1!)
    Q = 2 * d + 24
    nodes_w, weights_w = hermgauss(Q)
    # In w = sqrt(pi)*u, du = pi^{-1/2} dw, so:
    #   f(x) = pi^{-3/2} int_{R^3} g(w) exp(-||w||^2) cos(2 z1 w1) cos(2 z2 w2) cos(2 z3 w3) dw
    # Wait: check! F^{-1}[g(sqrt(pi)u) e^{-pi ||u||^2}](x)
    #   = int_{R^3} g(sqrt(pi)u) e^{-pi ||u||^2} e^{2*pi*i x.u} du
    #   Let w = sqrt(pi) u, z = sqrt(pi) x => 2*pi x.u = 2 z.w, du = pi^{-3/2} dw!
    #   Wait: notice our exact_1d_fourier_product normalized WITHOUT pi^{-1/2} per axis!
    #   CHECK: F^{-1}[e^{-pi u^2}](x) = e^{-pi x^2} = (1/sqrt(pi)) int e^{-w^2} e^{2 i z w} dw!
    #   YES! (1/sqrt(pi)) * int e^{-w^2} dw = (1/sqrt(pi)) * sqrt(pi) = 1!
    #   And since g(w) is EVEN in each w_j, e^{2 i z_j w_j} reduces to cos(2 z_j w_j)!
    G_grid = eval_g_hat_from_W_on_grid(W_f, alg["blocks_d"], nodes_w)
    inv_pi32 = math.pi ** (-1.5)

    # Check non-negativity of g_hat on the entire 54^3 quadrature grid (157,464 points!)
    min_G = float(np.min(G_grid))
    check(min_G >= -1e-10, f"g_hat negative on quadrature grid: {min_G:.3e}")

    # Test points z in the Weyl chamber: origin, critical vertices, facet centers, edge midpoints,
    # genuine optimal lattice contacts (Hoylman / Minkowski), and generic points
    geom = cert["geom"]
    if body == "cuboctahedron":
        q = float(F(geom["q_param"]))
        pts = [
            ("origin", (0.0, 0.0, 0.0)),
            ("square_center", (q, 0.0, 0.0)),
            ("triangle_center_hoylman_3", (2*q/3, 2*q/3, 2*q/3)),
            ("vertex", (q, q, 0.0)),
            ("sq_tri_edge_mid", (q, 0.5*q, 0.5*q)),
            ("hoylman_contact_1", (q, q/6, q/6)),
            ("hoylman_contact_2", (5*q/6, 5*q/6, q/3)),
            ("generic_1", (1.15*q, 0.65*q, 0.25*q)),
            ("generic_2", (0.95*q, 0.85*q, 0.45*q)),
        ]
    elif body == "octahedron":
        R = float(F(geom["R_poly_q"]))
        pts = [
            ("origin", (0.0, 0.0, 0.0)),
            ("vertex", (R, 0.0, 0.0)),
            ("edge_mid", (0.5*R, 0.5*R, 0.0)),
            ("face_center_minkowski_3", (R/3, R/3, R/3)),
            ("minkowski_contact_1", (R/2, R/3, R/6)),
            ("minkowski_contact_2", (2*R/3, R/6, R/6)),
            ("generic_1", (0.7*R, 0.35*R, 0.15*R)),
            ("generic_2", (0.55*R, 0.45*R, 0.25*R)),
        ]
    else:
        q = float(F(geom["q_param"]))
        s2 = math.sqrt(2.0)
        pts = [
            ("origin", (0.0, 0.0, 0.0)),
            ("octagon_center", (q, 0.0, 0.0)),
            ("triangle_center", ((1+s2)*q/3, (1+s2)*q/3, (1+s2)*q/3)),
            ("vertex", (q, q, (s2-1)*q)),
            ("oct_oct_edge_mid", (q, q, 0.0)),
            ("oct_tri_edge_mid", (q, 0.5*s2*q, 0.5*s2*q)),
            ("generic_1", (1.1*q, 0.7*q, 0.3*q)),
            ("generic_2", (0.95*q, 0.85*q, 0.65*q)),
        ]

    # Direct real-axis 54^3 Gauss-Hermite numerical cross-check of the continuous Fourier integral
    # (exact rational Fourier algebra is independently verified in verify_exact_translative.py).
    max_abs_err = 0.0
    for lbl, (z1, z2, z3) in pts:
        # 1. Direct real-axis 54^3 Gauss-Hermite quadrature of Fourier integral
        c1 = weights_w * np.cos(2.0 * z1 * nodes_w)
        c2 = weights_w * np.cos(2.0 * z2 * nodes_w)
        c3 = weights_w * np.cos(2.0 * z3 * nodes_w)
        f_quad = inv_pi32 * float(np.einsum("ijk,i,j,k->", G_grid, c1, c2, c3))

        # 2. Certified even-Hermite polynomial P(z) * exp(-||z||^2)
        q1 = eval_even_hermite_q(d, z1)
        q2 = eval_even_hermite_q(d, z2)
        q3 = eval_even_hermite_q(d, z3)
        P_val = 0.0
        for idx, ch in enumerate(c_herm_f):
            if ch == 0.0:
                continue
            for e1, e2, e3 in alg["orbits"][idx]:
                P_val += ch * q1[e1 // 2] * q2[e2 // 2] * q3[e3 // 2]
        f_cert = P_val * math.exp(-(z1 * z1 + z2 * z2 + z3 * z3))
        err = abs(f_quad - f_cert)
        max_abs_err = max(max_abs_err, err)
        check(err < 1e-10, f"Quadrature mismatch at {lbl}: quad={f_quad:.12e} vs cert={f_cert:.12e} (err={err:.3e})")
        if lbl != "origin":
            check(f_quad < 0.0 and f_cert < 0.0, f"Non-negative f(x) at {lbl}: quad={f_quad:.3e}, cert={f_cert:.3e}")

    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}"
    print(f"[QUADRATURE CROSS-CHECK PASS] {body} (Q={Q}^3={Q**3} nodes, Python {py_ver}, NumPy {np.__version__}): "
          f"min(g_hat_grid)={min_G:+.3e} (gate >= -1e-10), max|f_quad - f_cert|={max_abs_err:.3e} "
          f"(gate < 1e-10, Gaussian-weighted across {len(pts)} points)!", flush=True)


def main():
    if len(sys.argv) != 2:
        sys.exit("Usage: verify_quadrature_crosscheck.py <cert.json>")
    run_crosscheck(sys.argv[1])


if __name__ == "__main__":
    main()
