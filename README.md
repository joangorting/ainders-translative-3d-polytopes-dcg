# 3D Translative Polytope Packing Upper Bounds (`v1.0.0`, 21 December 2026)

Self-contained, computer-assisted release with Lean-checked exact rational positive-definiteness and polynomial/arithmetic certificates establishing new degree-30 ($d = 15$) translative packing upper bounds for four Platonic and Archimedean solids (via three polynomial witnesses), strictly improving upon all prior published peer-reviewed and thesis translative upper bounds—specifically Dostert–Guzmán–de Oliveira Filho–Vallentin (2017, *Discrete & Computational Geometry* 58, Table 6) and Pütz (2016, reported in Dostert's dissertation Table 3.3)—as well as our companion congruent ($\mathrm{SE}(3)$) packing preprints:

| Body | Optimal Lattice $\delta_L$ | Dostert et al. (2017, *DCG*) | Stronger Thesis Prior (Pütz / Dostert Thesis) | **Certified Bound (`v1.0.0`)** | Drop vs. Dostert 2017 | Gap to $\delta_L$ Closed |
|---|---:|---:|---:|---:|---:|---:|
| **Regular Tetrahedron** ($T$) | `18/49 ≈ 0.367346939` | `0.374568355` | `0.368333384` | **`0.367565074`** | `-0.007003281` | **96.98%** |
| **Regular Cuboctahedron** ($K_{\mathrm{co}}$) | `45/49 ≈ 0.918367347` | `0.936420888` | `0.920833460` | **`0.918912684`** | `-0.017508204` | **96.98%** |
| **Regular Octahedron** ($K_{\mathrm{oct}}$) | `18/19 ≈ 0.947368421` | `0.972912750` | — *(unchanged in thesis)* | **`0.950481232`** | `-0.022431518` | **87.81%** |
| **Regular Truncated Cube** ($K_{\mathrm{tc}}$) | `9/(5+3*sqrt(2)) ≈ 0.973747688` | `0.984519783` | `0.980578583` | **`0.976556065`** | `-0.007963718` | **73.93%** |

*(Regular Tetrahedron and Regular Cuboctahedron are certified simultaneously via the exact difference-body theorem $T - T = 2 K_{\mathrm{co}} = K_{\mathrm{co}} - K_{\mathrm{co}}$ and $\operatorname{vol}(T) = \frac{2}{5}\operatorname{vol}(K_{\mathrm{co}})$. Zong (2014, Adv. Math. 260) proved the geometric translative bound $90\sqrt{10}/(95\sqrt{10}-4) \le 0.960152714$ for the regular cuboctahedron and $\le 0.384061086$ for the regular tetrahedron. Companion congruent ($\mathrm{SE}(3)$) preprints by Anders Houlberg prove $\delta_C(K_{\mathrm{oct}}) \le 0.972854901$ (`10.5281/zenodo.25448100`, `aiXiv:2612.07821`) and $\delta_C(K_{\mathrm{co}}) \le 0.960157007$ (`10.5281/zenodo.25485097`, `aiXiv:2612.08209`), which also apply to translative packings by inclusion $\delta_T \le \delta_C$. Relative to Pütz's stronger thesis bounds, our bounds close 77.89% of the remaining gap for $T$ and $K_{\mathrm{co}}$ and 58.89% (`-0.004022518`) for $K_{\mathrm{tc}}$.)*

## Verification Architecture

1. **Exact-$\mathbb{Q}$ Algebra Verifier (`verify_exact_translative.py`, stdlib-only):**
   - Rejects Python `-O`/`-OO` and duplicate JSON keys (`object_pairs_hook`), pins release metadata (`d=15`, `deg=30`, `DEN=10^14`, body/filename association, tail multipliers, and target 9-digit ceilings).
   - Enforces a strict full-file canonical ASCII header grammar (rejecting non-ASCII bytes, `/*`, vertical tabs, injected macros, octal term indices, and negative square-root divisors), outward binary64 enclosures, and byte-for-byte parity with canonical header regeneration from JSON.
   - Verifies exact rational `LDL^T > 0` across all 90 PSD witness blocks (30 per polytope, 2,913/2,913 pivots strictly positive, exact `L D L^T == M`).
   - Reconstructs all 174 $O_h$-invariant Fourier monomials directly from `W_int` in $\pi$-free rescaled coordinates $z = \sqrt{\pi}x$.
   - Verifies the exact polynomial tail-SOS identity $P(z) + (\|z\|^2 - R_{\mathrm{tail}}^2) Q_1(z) + Q_2(z) \equiv 0$ in $\mathbb{Q}[z_1, z_2, z_3]$ (522/522 monomials identically zero).
   - Verifies exact round-trip conversion into the dyadic even-Hermite polynomial basis $q_k(z^2) = H_{2k}(\sqrt{2}z)/D_{2k} \in \mathbb{Q}[z^2]$.
   - Verifies Machin's rational $\pi^{3/2}$ lower bound, positive $\sqrt{2}$ bracket, exact volumes, exact tight 9-digit ceilings, and exact negativity in $\mathbb{Q}$ (and $\mathbb{Q}(\sqrt{2})$ for truncated-cube algebraic boundary points) at genuine optimal lattice contacts, vertices, edges, and facet centers.
2. **Independent $54^3$ Gauss–Hermite Quadrature Cross-Check (`verify_quadrature_crosscheck.py`):**
   - Evaluates $\mathcal{F}^{-1}[\widehat{f}](x)$ directly on $54^3 = 157{,}464$ real-axis nodes, enforcing Gaussian-weighted acceptance gates `min(g_hat_grid) >= -1e-10` and `max|f_quad - f_cert| < 1e-10`.
   - Archived environment and run (`logs/quadrature_54cubed.log`, Python 3.13.12, NumPy 2.5.5, Darwin `arm64`): `min(g_hat_grid) >= +1.519e-04` and observed discrepancies `<= 2.665e-15` across all three bodies.
3. **Pure-`Init` Lean 4 (`v4.33.1`) Certificate Kernel (`lean/`):**
   - Zero `sorry`, zero Mathlib, standard axioms only (`{propext, Classical.choice, Quot.sound}` programmatically enforced across all 118 declarations by `lean/verify_axioms.py`, which fails closed on any disallowed axiom or unexpected output).
   - Formally proves the Cholesky + diagonally-dominant remainder positive-definiteness theorem (`ExactPD.lean`) and constructs `translative_3d_master_witness` conjoining all 90 PSD blocks (2,913 total matrix dimensions summed directly from Lean list lengths), all 522 tail-SOS monomial zero-sums and length checks, parameter positivity, Machin's rational partial sums, positive $\sqrt{2}$ bracket, exact volumes, $R_{\mathrm{tail}}^2 > R_{\mathrm{poly}}^2$, exact bound formulas, tight 9-digit ceilings, and prior-art comparisons via `lake --wfail build`, `python3 -I verify_axioms.py`, and `lake env leanchecker --fresh Translative3DV1`. Full kernel transcript archived in `logs/lean_v4_33_1_transcript.log`.
   - *Explicit formalization boundary:* Analytic Cohn–Elkies theorem, difference-body geometry, real $\pi$/$\arctan$ remainder, Fourier/Gram expansion to `polyP`/`polySQ1`/`polyQ2` (verified in Layer 1), and 3D compact-domain negativity (verified in Layer 3) sit outside Lean.
4. **Zero-FMA Hardware `FE_UPWARD` C++17 3D Certifier (`certify_translative_3d.cpp`):**
   - Compiles with `-O3 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off -pthread` (zero warnings under both Apple Clang and GNU GCC 15).
   - Zero transcendental functions (`exp`/`sqrt`) inside polynomial evaluation; pure-polynomial factored 3D TM2 fed by 1D TM4 + exact tangent-Lagrange facet relaxation.
   - Startup validation of sorted/unique/complete terms and strict hardware outward square-root enclosures (`CERT_SQRT2`, `CERT_SQRT3`, `CERT_R_TAIL`) + per-thread `fesetround(FE_UPWARD)` + integer-bit `gradual_underflow_ok()` rejecting `DAZ`/`FTZ` + exact `__int128` binary-tree coverage accounting (`tree_ok=1`) + checked `fread`/`fputs`/`fclose` I/O + runtime FIPS-180-4 SHA-256 provenance binding.
   - Audited by `audit_fma.py` on each compiled target binary (disassembly including x86 FMA3/FMA4/AVX-512 FP16 complex `vfcmaddcph`/`vfcmaddcsh`, AArch64 `fmadd`/`fmla`/`fcmla`/`fmmla`, and fail-closed rejection of undecoded `<unknown>`/`.long`/`(bad)` instructions + mandatory `nm -u`/`nm -D -u` symbol table including `fmaf64`/`f32fmaf64`; scoped to decoded target executables and named imports) + external `#include` soundness harnesses (`test_soundness_translative.cpp`, including deterministic tie/zero-coordinate/edge/vertex/seam/sphere and NaN/Inf predicate checks) + 42 adversarial negative controls on `arm64` / 41 on `x86_64` (`test_negative_controls.py`).
   - *Archived provenance note:* Because compiled executables are not shipped in the source release, `bin_sha256` in `logs/cert_*_d15.log` (matching `logs/FMA_*.log`) is a recorded build digest; `make verify-all` builds fresh executables, binds `bin_sha256` directly via `--bin-dir`, and verifies exact deterministic leaf/depth/`worst_ub`/mass parity against the archived logs via `--compare-logdir`.

## Quick Verification Commands

```bash
# Full Python/C++ verification (exact-Q + 54^3 quadrature + fresh C++17 builds + zero-FMA + soundness + live 3D replay + archived replay parity + negative controls)
make SYM_PY=/path/to/python_with_numpy verify-all

# Lean 4 v4.33.1 formal kernel check + programmatic axiom allowlist (requires Lean v4.33.1)
make lean

# Complete release verification (SHA256SUMS + verify-all + lean + clean)
make SYM_PY=/path/to/python_with_numpy verify-release

# Compile publication paper (requires Tectonic)
make paper
```

## Layout

- `certs/`: Exact-$\mathbb{Q}$ JSON certificates (`cert_*_d15.json`) and canonical ASCII C++17 headers (`cert_*_d15.h`).
- `logs/`: Archived production C++17 3D branch-and-bound logs (`cert_*_d15.log`, `40.4 ms` total C++ B&B phase on 8 threads), matching FMA disassembly/symbol audits (`FMA_*.log`), `54^3` quadrature environment & output (`quadrature_54cubed.log`), and Lean 4 `v4.33.1` kernel transcript (`lean_v4_33_1_transcript.log`).
- `lean/`: Pure-`Init` Lean 4 `v4.33.1` source project (`Translative3DV1`, `verify_axioms.py`, zero `.lake/`).
- `paper/`: Self-contained Tectonic LaTeX manuscript (`translative_3d_polytopes_v1.tex`) and deterministically compiled PDF (`translative_3d_polytopes_v1.pdf`).
- `LICENSE`: MIT License (code, scripts, witness data, and Lean 4 formalization; manuscript text and tables under CC BY 4.0).
- `SHA256SUMS.txt`: Complete cryptographic manifest of every file in the release.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
