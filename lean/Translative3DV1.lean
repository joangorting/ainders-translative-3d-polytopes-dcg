import Translative3DV1.RatUtil
import Translative3DV1.ExactPD
import Translative3DV1.CertCuboctahedron
import Translative3DV1.CertOctahedron
import Translative3DV1.CertTruncatedCube

/-!
# Master Certificate Witness for 3D Translative Polytope Packing Bounds (`Translative3DV1`)

Pure-`Init` (zero Mathlib), zero-`sorry`, standard-axioms-only Lean 4 v4.33.1 formalization
verifying the exact rational certificate layer:
1. Strict positive-definiteness of ALL 90 PSD witness blocks (2,913/2,913 pivots derived directly
   from matrix list dimensions) via `checkCholeskyDDInt_sound`.
2. Exact coefficientwise zero-sum of the 522 = 3 × 174 tail-SOS polynomial entries via
   `checkPolySumZero_sound`.
3. Exact rational arithmetic for Machin partial sums, positive `sqrt(2)` bracket, polytope
   volume formulas, `R_tail^2 > R_poly^2`, exact bound identities, tight 9-digit ceilings,
   and prior-art comparisons against Dostert et al. (2017, DCG), Pütz (2016), and Zong (2014).

Components outside Lean (verified in the companion manuscript, `verify_exact_translative.py`,
and the zero-FMA `FE_UPWARD` C++17 certifier `certify_translative_3d.cpp`): the analytic
Cohn–Elkies theorem, difference-body geometry, real `pi`/`arctan` remainder justification,
Fourier transform mapping `W`/`S1`/`S2` to `polyP`/`polySQ1`/`polyQ2`, and compact-domain 3D
branch-and-bound negativity.
-/

namespace Translative3DV1

def qAdd (a b : Int × Int) : Int × Int := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def qSub (a b : Int × Int) : Int × Int := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)
def qScale (c : Int) (a : Int × Int) : Int × Int := (c * a.1, a.2)
def intPow (m : Int) : Nat → Int
  | 0 => 1
  | n + 1 => m * intPow m n

def arctanLoPair (m : Int) (pairs : Nat) : Int × Int :=
  let rec go (j : Nat) (acc : Int × Int) : Int × Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let k := j'
      let den : Int := (2 * k + 1 : Int) * intPow m (2 * k + 1)
      let num : Int := if k % 2 = 0 then 1 else -1
      go j' (qAdd acc (num, den))
  go (2 * pairs) (0, 1)

def arctanHiPair (m : Int) (pairs : Nat) : Int × Int :=
  let k := 2 * pairs
  let den : Int := (2 * k + 1 : Int) * intPow m (2 * k + 1)
  qAdd (arctanLoPair m pairs) (1, den)

def piMachinLoPair : Int × Int :=
  qSub (qScale 16 (arctanLoPair 5 12)) (qScale 4 (arctanHiPair 239 4))

def master_pi_lo_num : Int := 314159265358979323846
def master_pi_lo_den : Int := 100000000000000000000
def master_pi32_lo_num : Int := 1392081999207926961
def master_pi32_lo_den : Int := 250000000000000000

theorem master_pi_lo_le_machin :
    (0 : Int) < piMachinLoPair.2 ∧ master_pi_lo_num * piMachinLoPair.2 ≤ piMachinLoPair.1 * master_pi_lo_den := by decide

theorem master_pi32_lower_from_machin :
    (0 : Int) < master_pi32_lo_num ∧ (0 : Int) < master_pi32_lo_den ∧
    master_pi32_lo_num * master_pi32_lo_num * (master_pi_lo_den * master_pi_lo_den * master_pi_lo_den) <
      (master_pi_lo_num * master_pi_lo_num * master_pi_lo_num) * (master_pi32_lo_den * master_pi32_lo_den) := by decide

theorem master_total_pivots_2913 :
    CertCuboctahedron.pivot_sum + CertOctahedron.pivot_sum + CertTruncatedCube.pivot_sum = 2913 := by
  rw [CertCuboctahedron.pivots_count, CertOctahedron.pivots_count, CertTruncatedCube.pivots_count]

structure Translative3DMasterWitness : Prop where
  pi_machin : (0 : Int) < piMachinLoPair.2 ∧ master_pi_lo_num * piMachinLoPair.2 ≤ piMachinLoPair.1 * master_pi_lo_den
  pi32_sq_lt_pi3 : (0 : Int) < master_pi32_lo_num ∧ (0 : Int) < master_pi32_lo_den ∧
    master_pi32_lo_num * master_pi32_lo_num * (master_pi_lo_den * master_pi_lo_den * master_pi_lo_den) <
      (master_pi_lo_num * master_pi_lo_num * master_pi_lo_num) * (master_pi32_lo_den * master_pi32_lo_den)
  co_all_pd : CertCuboctahedron.all_pd_prop
  oc_all_pd : CertOctahedron.all_pd_prop
  tc_all_pd : CertTruncatedCube.all_pd_prop
  co_tail_id : ∀ B : Nat → Rat, evalPolyPairs B 0 CertCuboctahedron.polyP + evalPolyPairs B 0 CertCuboctahedron.polySQ1 + evalPolyPairs B 0 CertCuboctahedron.polyQ2 = 0
  oc_tail_id : ∀ B : Nat → Rat, evalPolyPairs B 0 CertOctahedron.polyP + evalPolyPairs B 0 CertOctahedron.polySQ1 + evalPolyPairs B 0 CertOctahedron.polyQ2 = 0
  tc_tail_id : ∀ B : Nat → Rat, evalPolyPairs B 0 CertTruncatedCube.polyP + evalPolyPairs B 0 CertTruncatedCube.polySQ1 + evalPolyPairs B 0 CertTruncatedCube.polyQ2 = 0
  co_monomials : CertCuboctahedron.polyP.length = 174 ∧ CertCuboctahedron.polySQ1.length = 174 ∧ CertCuboctahedron.polyQ2.length = 174
  oc_monomials : CertOctahedron.polyP.length = 174 ∧ CertOctahedron.polySQ1.length = 174 ∧ CertOctahedron.polyQ2.length = 174
  tc_monomials : CertTruncatedCube.polyP.length = 174 ∧ CertTruncatedCube.polySQ1.length = 174 ∧ CertTruncatedCube.polyQ2.length = 174
  co_params_pos : (0 : Int) < CertCuboctahedron.q_num ∧ (0 : Int) < CertCuboctahedron.q_den ∧ (0 : Int) < CertCuboctahedron.volCo_num ∧ (0 : Int) < CertCuboctahedron.volCo_den ∧
    (0 : Int) < CertCuboctahedron.f0_num ∧ (0 : Int) < CertCuboctahedron.f0_den ∧ (0 : Int) < CertCuboctahedron.g0_num ∧ (0 : Int) < CertCuboctahedron.g0_den ∧
    (0 : Int) < CertCuboctahedron.pi32_lo_num ∧ (0 : Int) < CertCuboctahedron.pi32_lo_den ∧ (0 : Int) < CertCuboctahedron.R2_num ∧ (0 : Int) < CertCuboctahedron.R2_den ∧
    (0 : Int) < CertCuboctahedron.bound_num ∧ (0 : Int) < CertCuboctahedron.bound_den ∧ CertCuboctahedron.bound_num < CertCuboctahedron.bound_den ∧
    (0 : Int) < CertCuboctahedron.tet_bound_num ∧ (0 : Int) < CertCuboctahedron.tet_bound_den ∧ CertCuboctahedron.tet_bound_num < CertCuboctahedron.tet_bound_den
  oc_params_pos : (0 : Int) < CertOctahedron.Rpoly_num ∧ (0 : Int) < CertOctahedron.Rpoly_den ∧ (0 : Int) < CertOctahedron.volOct_num ∧ (0 : Int) < CertOctahedron.volOct_den ∧
    (0 : Int) < CertOctahedron.f0_num ∧ (0 : Int) < CertOctahedron.f0_den ∧ (0 : Int) < CertOctahedron.g0_num ∧ (0 : Int) < CertOctahedron.g0_den ∧
    (0 : Int) < CertOctahedron.pi32_lo_num ∧ (0 : Int) < CertOctahedron.pi32_lo_den ∧ (0 : Int) < CertOctahedron.R2_num ∧ (0 : Int) < CertOctahedron.R2_den ∧
    (0 : Int) < CertOctahedron.bound_num ∧ (0 : Int) < CertOctahedron.bound_den ∧ CertOctahedron.bound_num < CertOctahedron.bound_den
  tc_params_pos : (0 : Int) < CertTruncatedCube.q_num ∧ (0 : Int) < CertTruncatedCube.q_den ∧ (0 : Int) < CertTruncatedCube.volFac_num ∧ (0 : Int) < CertTruncatedCube.volFac_den ∧
    (0 : Int) < CertTruncatedCube.f0_num ∧ (0 : Int) < CertTruncatedCube.f0_den ∧ (0 : Int) < CertTruncatedCube.g0_num ∧ (0 : Int) < CertTruncatedCube.g0_den ∧
    (0 : Int) < CertTruncatedCube.pi32_lo_num ∧ (0 : Int) < CertTruncatedCube.pi32_lo_den ∧ (0 : Int) < CertTruncatedCube.R2_num ∧ (0 : Int) < CertTruncatedCube.R2_den ∧
    (0 : Int) < CertTruncatedCube.bound_num ∧ (0 : Int) < CertTruncatedCube.bound_den ∧ CertTruncatedCube.bound_num < CertTruncatedCube.bound_den
  co_vol_exact : CertCuboctahedron.volCo_num * (6 * CertCuboctahedron.q_den * CertCuboctahedron.q_den * CertCuboctahedron.q_den) = 5 * (CertCuboctahedron.q_num * CertCuboctahedron.q_num * CertCuboctahedron.q_num) * CertCuboctahedron.volCo_den
  oc_vol_exact : CertOctahedron.volOct_num * (6 * CertOctahedron.Rpoly_den * CertOctahedron.Rpoly_den * CertOctahedron.Rpoly_den) = (CertOctahedron.Rpoly_num * CertOctahedron.Rpoly_num * CertOctahedron.Rpoly_num) * CertOctahedron.volOct_den
  tc_vol_exact : CertTruncatedCube.volFac_num * (3 * CertTruncatedCube.q_den * CertTruncatedCube.q_den * CertTruncatedCube.q_den) = 7 * (CertTruncatedCube.q_num * CertTruncatedCube.q_num * CertTruncatedCube.q_num) * CertTruncatedCube.volFac_den
  co_tail_gt_poly : 2 * CertCuboctahedron.q_num * CertCuboctahedron.q_num * CertCuboctahedron.R2_den < CertCuboctahedron.R2_num * CertCuboctahedron.q_den * CertCuboctahedron.q_den
  oc_tail_gt_poly : CertOctahedron.Rpoly_num * CertOctahedron.Rpoly_num * CertOctahedron.R2_den < CertOctahedron.R2_num * CertOctahedron.Rpoly_den * CertOctahedron.Rpoly_den
  tc_tail_gt_poly : let lhs_n := 5 * CertTruncatedCube.q_num * CertTruncatedCube.q_num * CertTruncatedCube.R2_den - CertTruncatedCube.R2_num * CertTruncatedCube.q_den * CertTruncatedCube.q_den
    let lhs_d := CertTruncatedCube.q_den * CertTruncatedCube.q_den * CertTruncatedCube.R2_den
    (0 : Int) < lhs_n ∧ lhs_n * lhs_n * (CertTruncatedCube.q_den * CertTruncatedCube.q_den * CertTruncatedCube.q_den * CertTruncatedCube.q_den) < 8 * (CertTruncatedCube.q_num * CertTruncatedCube.q_num * CertTruncatedCube.q_num * CertTruncatedCube.q_num) * (lhs_d * lhs_d)
  co_bound_eq : (CertCuboctahedron.volCo_num * CertCuboctahedron.f0_num * CertCuboctahedron.g0_den * CertCuboctahedron.pi32_lo_den) * CertCuboctahedron.bound_den =
    CertCuboctahedron.bound_num * (CertCuboctahedron.volCo_den * CertCuboctahedron.f0_den * CertCuboctahedron.g0_num * CertCuboctahedron.pi32_lo_num)
  tet_two_fifths : 2 * CertCuboctahedron.bound_num * CertCuboctahedron.tet_bound_den = 5 * CertCuboctahedron.bound_den * CertCuboctahedron.tet_bound_num
  oc_bound_eq : (CertOctahedron.volOct_num * CertOctahedron.f0_num * CertOctahedron.g0_den * CertOctahedron.pi32_lo_den) * CertOctahedron.bound_den =
    CertOctahedron.bound_num * (CertOctahedron.volOct_den * CertOctahedron.f0_den * CertOctahedron.g0_num * CertOctahedron.pi32_lo_num)
  tc_sqrt2 : (0 : Int) < CertTruncatedCube.s2_lo_num ∧ (0 : Int) < CertTruncatedCube.s2_lo_den ∧
    (0 : Int) < CertTruncatedCube.s2_hi_num ∧ (0 : Int) < CertTruncatedCube.s2_hi_den ∧
    CertTruncatedCube.s2_lo_num * CertTruncatedCube.s2_hi_den < CertTruncatedCube.s2_hi_num * CertTruncatedCube.s2_lo_den ∧
    CertTruncatedCube.s2_lo_num * CertTruncatedCube.s2_lo_num < 2 * CertTruncatedCube.s2_lo_den * CertTruncatedCube.s2_lo_den ∧
    2 * CertTruncatedCube.s2_hi_den * CertTruncatedCube.s2_hi_den < CertTruncatedCube.s2_hi_num * CertTruncatedCube.s2_hi_num
  tc_bound_eq : (CertTruncatedCube.volFac_num * (CertTruncatedCube.s2_hi_num - CertTruncatedCube.s2_hi_den) * CertTruncatedCube.f0_num * CertTruncatedCube.g0_den * CertTruncatedCube.pi32_lo_den) * CertTruncatedCube.bound_den =
    CertTruncatedCube.bound_num * (CertTruncatedCube.volFac_den * CertTruncatedCube.s2_hi_den * CertTruncatedCube.f0_den * CertTruncatedCube.g0_num * CertTruncatedCube.pi32_lo_num)
  co_ceil : (0 : Int) < CertCuboctahedron.bound_num ∧ (0 : Int) < CertCuboctahedron.bound_den ∧
    (CertCuboctahedron.ceil_num - 1) * CertCuboctahedron.bound_den < CertCuboctahedron.bound_num * CertCuboctahedron.ceil_den ∧
    CertCuboctahedron.bound_num * CertCuboctahedron.ceil_den ≤ CertCuboctahedron.ceil_num * CertCuboctahedron.bound_den
  tet_ceil : (0 : Int) < CertCuboctahedron.tet_bound_num ∧ (0 : Int) < CertCuboctahedron.tet_bound_den ∧
    (CertCuboctahedron.tet_ceil_num - 1) * CertCuboctahedron.tet_bound_den < CertCuboctahedron.tet_bound_num * CertCuboctahedron.ceil_den ∧
    CertCuboctahedron.tet_bound_num * CertCuboctahedron.ceil_den ≤ CertCuboctahedron.tet_ceil_num * CertCuboctahedron.tet_bound_den
  oc_ceil : (0 : Int) < CertOctahedron.bound_num ∧ (0 : Int) < CertOctahedron.bound_den ∧
    (CertOctahedron.ceil_num - 1) * CertOctahedron.bound_den < CertOctahedron.bound_num * CertOctahedron.ceil_den ∧
    CertOctahedron.bound_num * CertOctahedron.ceil_den ≤ CertOctahedron.ceil_num * CertOctahedron.bound_den
  tc_ceil : (0 : Int) < CertTruncatedCube.bound_num ∧ (0 : Int) < CertTruncatedCube.bound_den ∧
    (CertTruncatedCube.ceil_num - 1) * CertTruncatedCube.bound_den < CertTruncatedCube.bound_num * CertTruncatedCube.ceil_den ∧
    CertTruncatedCube.bound_num * CertTruncatedCube.ceil_den ≤ CertTruncatedCube.ceil_num * CertTruncatedCube.bound_den
  co_beats : CertCuboctahedron.ceil_num < 920833460 ∧ CertCuboctahedron.ceil_num < 936420888 ∧ CertCuboctahedron.ceil_num < 960152714 ∧ CertCuboctahedron.tet_ceil_num < 368333384 ∧ CertCuboctahedron.tet_ceil_num < 374568355 ∧ CertCuboctahedron.tet_ceil_num < 384061086
  oc_beats : CertOctahedron.ceil_num < 972912750
  tc_beats : CertTruncatedCube.ceil_num < 980578583 ∧ CertTruncatedCube.ceil_num < 984519783
  pivots_2913 : CertCuboctahedron.pivot_sum + CertOctahedron.pivot_sum + CertTruncatedCube.pivot_sum = 2913

theorem translative_3d_master_witness : Translative3DMasterWitness where
  pi_machin := master_pi_lo_le_machin
  pi32_sq_lt_pi3 := master_pi32_lower_from_machin
  co_all_pd := CertCuboctahedron.all_pd
  oc_all_pd := CertOctahedron.all_pd
  tc_all_pd := CertTruncatedCube.all_pd
  co_tail_id := CertCuboctahedron.tail_sos_poly_identity
  oc_tail_id := CertOctahedron.tail_sos_poly_identity
  tc_tail_id := CertTruncatedCube.tail_sos_poly_identity
  co_monomials := CertCuboctahedron.monomials_count
  oc_monomials := CertOctahedron.monomials_count
  tc_monomials := CertTruncatedCube.monomials_count
  co_params_pos := CertCuboctahedron.params_pos
  oc_params_pos := CertOctahedron.params_pos
  tc_params_pos := CertTruncatedCube.params_pos
  co_vol_exact := CertCuboctahedron.vol_cuboctahedron_exact
  oc_vol_exact := CertOctahedron.vol_octahedron_exact
  tc_vol_exact := CertTruncatedCube.vol_factor_exact
  co_tail_gt_poly := CertCuboctahedron.tail_gt_poly_cuboctahedron
  oc_tail_gt_poly := CertOctahedron.tail_gt_poly_octahedron
  tc_tail_gt_poly := CertTruncatedCube.tail_gt_poly_truncated_cube
  co_bound_eq := CertCuboctahedron.bound_formula_exact
  tet_two_fifths := CertCuboctahedron.tetrahedron_two_fifths_exact
  oc_bound_eq := CertOctahedron.bound_formula_exact
  tc_sqrt2 := CertTruncatedCube.sqrt2_bracket
  tc_bound_eq := CertTruncatedCube.bound_formula_exact
  co_ceil := CertCuboctahedron.bound_le_ceil
  tet_ceil := CertCuboctahedron.tet_bound_le_ceil
  oc_ceil := CertOctahedron.bound_le_ceil
  tc_ceil := CertTruncatedCube.bound_le_ceil
  co_beats := CertCuboctahedron.beats_prior_art
  oc_beats := CertOctahedron.beats_dostert
  tc_beats := CertTruncatedCube.beats_dostert_and_putz
  pivots_2913 := master_total_pivots_2913

end Translative3DV1
