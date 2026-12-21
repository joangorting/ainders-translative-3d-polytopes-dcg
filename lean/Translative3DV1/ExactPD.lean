import Translative3DV1.RatUtil

/-!
# Exact Rational Positive-Definiteness & Tail-SOS Certification (`Translative3DV1.ExactPD`)

Pure-`Init` (zero Mathlib), zero-`sorry` formalization proving:
1. **General `RationalLDLT` Non-Negativity Theorem** (`ldlt_quadForm_nonneg`).
2. **General Exact Cholesky + Strictly Diagonally Dominant Remainder Theorem**
   (`choleskyDD_quadForm_sound`):
   If `E(i, j) = M(i, j) - (1 / S^2) * ∑_k R(i, k) * R(j, k)` is symmetric and strictly
   diagonally dominant (`∑_{j ≠ i} |E(i, j)| < E(i, i)` for all `i < n`), then `M` is
   strictly positive definite over `ℚ`.
3. **Fast Kernel Checkers** (`checkCholeskyDDInt`, `checkCholeskyDDRat`) with full formal
   soundness proofs (`checkCholeskyDDInt_sound`, `checkCholeskyDDRat_sound`).
4. **Exact Tail-SOS Non-Positivity & Polynomial Zero-Sum Soundness**
   (`tail_sos_nonpos`, `tail_sos_neg`, `checkPolySumZero_sound`).
-/

namespace Translative3DV1

/-! ## 1. Quadratic Forms & General Exact Rational `LDL^T` Theorem -/

/-- Quadratic form `v^T M v = ∑_{i<n} ∑_{j<n} v_i M_{i,j} v_j`. -/
def quadFormFn (n : Nat) (M : Nat → Nat → Rat) (v : Nat → Rat) : Rat :=
  sumRange n (fun i => sumRange n (fun j => v i * M i j * v j))

/-- Exact rational `LDL^T` factorization witness for an `n × n` matrix `M`. -/
structure RationalLDLT (n : Nat) (M : Nat → Nat → Rat) where
  L : Nat → Nat → Rat
  D : Nat → Rat
  hunit : ∀ i, i < n → L i i = 1
  hlower : ∀ i j, i < n → j < n → i < j → L i j = 0
  hpos : ∀ k, k < n → 0 < D k
  hfac : ∀ i j, i < n → j < n → M i j = sumRange n (fun k => L i k * D k * L j k)

theorem ldlt_quadForm_eq {n : Nat} {M : Nat → Nat → Rat} (w : RationalLDLT n M) (v : Nat → Rat) :
    quadFormFn n M v =
      sumRange n (fun k => w.D k * (sumRange n (fun i => w.L i k * v i)) *
        (sumRange n (fun j => w.L j k * v j))) := by
  unfold quadFormFn
  have h1 : sumRange n (fun i => sumRange n (fun j => v i * M i j * v j)) =
      sumRange n (fun i => sumRange n (fun j =>
        sumRange n (fun k => w.D k * (w.L i k * v i) * (w.L j k * v j)))) := by
    apply sumRange_congr; intro i hi
    apply sumRange_congr; intro j hj
    rw [w.hfac i j hi hj, ← sumRange_mul_left, ← sumRange_mul_right]
    apply sumRange_congr; intro k _
    grind
  rw [h1]
  have h2 : sumRange n (fun i => sumRange n (fun j =>
        sumRange n (fun k => w.D k * (w.L i k * v i) * (w.L j k * v j)))) =
      sumRange n (fun i => sumRange n (fun k =>
        sumRange n (fun j => w.D k * (w.L i k * v i) * (w.L j k * v j)))) := by
    apply sumRange_congr; intro i _
    exact sumRange_swap n n _
  rw [h2, sumRange_swap]
  apply sumRange_congr; intro k _
  have h3 : sumRange n (fun i => sumRange n (fun j => w.D k * (w.L i k * v i) * (w.L j k * v j))) =
      sumRange n (fun i => (w.D k * (w.L i k * v i)) * sumRange n (fun j => w.L j k * v j)) := by
    apply sumRange_congr; intro i _
    rw [sumRange_mul_left]
  rw [h3, sumRange_mul_right, sumRange_mul_left]

theorem ldlt_quadForm_nonneg {n : Nat} {M : Nat → Nat → Rat} (w : RationalLDLT n M) (v : Nat → Rat) :
    0 ≤ quadFormFn n M v := by
  rw [ldlt_quadForm_eq w v]
  apply sumRange_nonneg; intro k hk
  have hD : 0 < w.D k := w.hpos k hk
  let s := sumRange n (fun i => w.L i k * v i)
  have hsq : 0 ≤ s * s := rat_sq_nonneg s
  have hre : w.D k * s * s = w.D k * (s * s) := by grind
  change 0 ≤ w.D k * s * s
  rw [hre]
  exact Rat.mul_nonneg (by grind) hsq

/-! ## 2. General Exact Cholesky + Strictly Diagonally Dominant Remainder Theorem -/

/-- Strictly diagonally dominant symmetric matrix `E` satisfies
    `v^T E v ≥ ∑_{i < n} (E_{ii} - ∑_{j ≠ i} |E_{ij}|) v_i^2`. -/
theorem diagDom_quadForm_ge (n : Nat) (E : Nat → Nat → Rat)
    (hsym : ∀ i j, i < n → j < n → E i j = E j i) (v : Nat → Rat) :
    sumRange n (fun i =>
      (E i i - sumRange n (fun j => if j = i then 0 else ratAbs (E i j))) * (v i * v i))
      ≤ quadFormFn n E v := by
  -- 2 * (v^T E v) - 2 * RHS = ∑_{i,j} (if j = i then 0 else |E_{ij}| (v_i^2 + v_j^2) + 2 E_{ij} v_i v_j) ≥ 0
  have hpair : ∀ i j, i < n → j < n →
      0 ≤ (if j = i then (0 : Rat) else ratAbs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j) := by
    intro i j _ _
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      have hb := rat_abs_quad_bound (E i j) (v i) (v j)
      unfold ratAbs
      grind
  have htot_nonneg :
      0 ≤ sumRange n (fun i => sumRange n (fun j =>
        if j = i then (0 : Rat)
        else ratAbs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j)) :=
    sumRange_nonneg n _ (fun i hi => sumRange_nonneg n _ (fun j hj => hpair i j hi hj))
  -- Split into A + B + C:
  --   A = ∑_i ∑_j (if j = i then 0 else |E_{ij}| v_i^2)
  --   B = ∑_i ∑_j (if j = i then 0 else |E_{ij}| v_j^2) = A  (by swap & symmetry!)
  --   C = ∑_i ∑_j (if j = i then 0 else 2 E_{ij} v_i v_j) = 2 * quadFormFn n E v - 2 * ∑_i E_{ii} v_i^2
  let A := sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v i * v i)))
  let B := sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v j * v j)))
  let C := sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else 2 * E i j * v i * v j))
  have hsplit : sumRange n (fun i => sumRange n (fun j =>
        if j = i then (0 : Rat)
        else ratAbs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j)) = A + B + C := by
    have h1 : ∀ i, sumRange n (fun j =>
          if j = i then (0 : Rat)
          else ratAbs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j) =
        (sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v i * v i)) +
         sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v j * v j))) +
         sumRange n (fun j => if j = i then (0 : Rat) else 2 * E i j * v i * v j) := by
      intro i
      rw [← sumRange_add, ← sumRange_add]
      apply sumRange_congr; intro j _
      by_cases hji : j = i
      · simp [hji]; grind
      · simp only [hji, ↓reduceIte]; grind
    have h2 := sumRange_congr (n := n) (fun i _ => h1 i)
    rw [h2, sumRange_add, sumRange_add]
  have hAB : B = A := by
    change sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v j * v j))) =
           sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j) * (v i * v i)))
    rw [sumRange_swap]
    apply sumRange_congr; intro j hj
    apply sumRange_congr; intro i hi
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte, hsym i j hi hj]
  have hA_eq : A = sumRange n (fun i =>
      sumRange n (fun j => if j = i then (0 : Rat) else ratAbs (E i j)) * (v i * v i)) := by
    apply sumRange_congr; intro i _
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro j _
    by_cases hji : j = i <;> simp [hji]
  have hdiag_sum : ∀ i, i < n →
      sumRange n (fun j => if j = i then 2 * E i j * v i * v j else (0 : Rat)) = 2 * E i i * (v i * v i) := by
    intro i hi
    have hgen : ∀ m, m ≤ n →
        sumRange m (fun j => if j = i then 2 * E i j * v i * v j else (0 : Rat)) =
          if i < m then 2 * E i i * (v i * v i) else 0 := by
      intro m hm
      induction m with
      | zero => simp [sumRange]
      | succ m' ih =>
        rw [sumRange_succ, ih (by omega)]
        by_cases hlt : i < m'
        · have h1 : i < m' + 1 := by omega
          have h2 : m' ≠ i := by omega
          simp only [hlt, h1, h2, ↓reduceIte]; grind
        · by_cases heq : m' = i
          · subst heq
            have h1 : m' < m' + 1 := Nat.lt_succ_self m'
            have h2 : ¬ (m' < m') := by omega
            simp only [h1, h2, ↓reduceIte]; grind
          · have h1 : ¬ (i < m' + 1) := by omega
            simp only [hlt, h1, heq, ↓reduceIte]; grind
    have hs := hgen n (Nat.le_refl n)
    simp only [hi, ↓reduceIte] at hs
    exact hs
  have hC_eq : C + sumRange n (fun i => 2 * E i i * (v i * v i)) = 2 * quadFormFn n E v := by
    unfold quadFormFn
    rw [← sumRange_mul_left]
    have hstep : sumRange n (fun i => 2 * E i i * (v i * v i)) =
        sumRange n (fun i => sumRange n (fun j => if j = i then 2 * E i j * v i * v j else (0 : Rat))) :=
      sumRange_congr (fun i hi => (hdiag_sum i hi).symm)
    rw [hstep]
    change sumRange n (fun i => sumRange n (fun j => if j = i then (0 : Rat) else 2 * E i j * v i * v j)) +
           sumRange n (fun i => sumRange n (fun j => if j = i then 2 * E i j * v i * v j else (0 : Rat))) =
           sumRange n (fun i => 2 * sumRange n (fun j => v i * E i j * v j))
    rw [← sumRange_add]
    apply sumRange_congr; intro i _
    rw [← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr; intro j _
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; grind
    · simp only [hji, ↓reduceIte]; grind
  have hRHS : 2 * sumRange n (fun i =>
      (E i i - sumRange n (fun j => if j = i then 0 else ratAbs (E i j))) * (v i * v i)) =
      sumRange n (fun i => 2 * E i i * (v i * v i)) - 2 * A := by
    rw [hA_eq, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_sub]
    apply sumRange_congr; intro i _; grind
  rw [hsplit, hAB] at htot_nonneg
  grind

/-- **THEOREM (Exact Cholesky + Diagonally-Dominant Remainder Strict Positive Definiteness):**
    If `0 < S`, `E(i,j) = M(i,j) - (1/(S*S)) * ∑_{k<n} R(i,k)*R(j,k)` is symmetric and strictly
    diagonally dominant, then `v^T M v ≥ 0` for all `v` and `v^T M v > 0` for all nonzero `v`. -/
theorem choleskyDD_quadForm_sound (n : Nat) (S : Rat) (hS : 0 < S)
    (M R : Nat → Nat → Rat)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hdom : ∀ i, i < n →
      sumRange n (fun j => if j = i then 0 else
        ratAbs (M i j - (1 / (S * S)) * sumRange n (fun k => R i k * R j k))) <
      (M i i - (1 / (S * S)) * sumRange n (fun k => R i k * R i k)))
    (v : Nat → Rat) :
    0 ≤ quadFormFn n M v ∧ ((∃ k, k < n ∧ v k ≠ 0) → 0 < quadFormFn n M v) := by
  let invS2 : Rat := 1 / (S * S)
  let E : Nat → Nat → Rat := fun i j => M i j - invS2 * sumRange n (fun k => R i k * R j k)
  have hS2_pos : 0 < S * S := rat_mul_pos hS hS
  have hinvS2_pos : 0 < invS2 := rat_div_pos (by decide) hS2_pos
  have hEsym : ∀ i j, i < n → j < n → E i j = E j i := by
    intro i j hi hj
    change M i j - invS2 * sumRange n (fun k => R i k * R j k) =
           M j i - invS2 * sumRange n (fun k => R j k * R i k)
    rw [hsym i j hi hj]
    congr 2
    apply sumRange_congr; intro k _; grind
  -- Decompose v^T M v = invS2 * ∑_k (∑_i R_{ik} v_i)^2 + v^T E v
  have hdecomp : quadFormFn n M v =
      invS2 * sumRange n (fun k =>
        (sumRange n (fun i => R i k * v i)) * (sumRange n (fun j => R j k * v j))) +
      quadFormFn n E v := by
    unfold quadFormFn
    have hgram : invS2 * sumRange n (fun k =>
          (sumRange n (fun i => R i k * v i)) * (sumRange n (fun j => R j k * v j))) =
        sumRange n (fun i => sumRange n (fun j =>
          v i * (invS2 * sumRange n (fun k => R i k * R j k)) * v j)) := by
      have hstep1 : sumRange n (fun i => sumRange n (fun j =>
            v i * (invS2 * sumRange n (fun k => R i k * R j k)) * v j)) =
          sumRange n (fun i => sumRange n (fun j =>
            sumRange n (fun k => invS2 * ((R i k * v i) * (R j k * v j))))) := by
        apply sumRange_congr; intro i _
        apply sumRange_congr; intro j _
        rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_right]
        apply sumRange_congr; intro k _; grind
      rw [hstep1]
      have hstep2 : sumRange n (fun i => sumRange n (fun j =>
            sumRange n (fun k => invS2 * ((R i k * v i) * (R j k * v j))))) =
          sumRange n (fun i => sumRange n (fun k =>
            sumRange n (fun j => invS2 * ((R i k * v i) * (R j k * v j))))) := by
        apply sumRange_congr; intro i _
        exact sumRange_swap n n _
      rw [hstep2, sumRange_swap, ← sumRange_mul_left]
      apply sumRange_congr; intro k _
      have hstep3 : sumRange n (fun i => sumRange n (fun j => invS2 * ((R i k * v i) * (R j k * v j)))) =
          sumRange n (fun i => (invS2 * (R i k * v i)) * sumRange n (fun j => R j k * v j)) := by
        apply sumRange_congr; intro i _
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro j _; grind
      rw [hstep3, ← sumRange_mul_right, ← sumRange_mul_left]
      grind
    rw [hgram, ← sumRange_add]
    apply sumRange_congr; intro i _
    rw [← sumRange_add]
    apply sumRange_congr; intro j _
    change v i * M i j * v j =
      v i * (invS2 * sumRange n (fun k => R i k * R j k)) * v j +
      v i * (M i j - invS2 * sumRange n (fun k => R i k * R j k)) * v j
    grind
  have hgram_nonneg : 0 ≤ invS2 * sumRange n (fun k =>
      (sumRange n (fun i => R i k * v i)) * (sumRange n (fun j => R j k * v j))) := by
    apply Rat.mul_nonneg (by grind)
    apply sumRange_nonneg; intro k _
    exact rat_sq_nonneg _
  have hE_ge := diagDom_quadForm_ge n E hEsym v
  have hmargin_nonneg : ∀ i, i < n →
      0 ≤ (E i i - sumRange n (fun j => if j = i then 0 else ratAbs (E i j))) * (v i * v i) := by
    intro i hi
    have hmi : 0 < E i i - sumRange n (fun j => if j = i then 0 else ratAbs (E i j)) := by
      have hd := hdom i hi; grind
    exact Rat.mul_nonneg (by grind) (rat_sq_nonneg (v i))
  have hE_nonneg : 0 ≤ quadFormFn n E v := by
    have hs := sumRange_nonneg n _ hmargin_nonneg
    grind
  constructor
  · rw [hdecomp]; grind
  · intro hex
    rcases hex with ⟨k0, hk0, hvk0⟩
    have hm0 : 0 < (E k0 k0 - sumRange n (fun j => if j = k0 then 0 else ratAbs (E k0 j))) * (v k0 * v k0) := by
      have hd := hdom k0 hk0
      exact rat_mul_pos (by grind) (rat_sq_pos_of_ne_zero hvk0)
    have hE_pos : 0 < quadFormFn n E v := by
      have hs := rat_sum_pos hmargin_nonneg ⟨k0, hk0, hm0⟩
      grind
    rw [hdecomp]; grind

/-! ## 3. Fast Tail-Recursive Kernel Checkers & Soundness Proofs -/

/-- Exact dot product of two integer lists (tail-recursive for fast kernel reduction). -/
def dotIntAcc (acc : Int) : List Int → List Int → Int
  | [], _ => acc
  | _, [] => acc
  | a :: as, b :: bs => dotIntAcc (acc + a * b) as bs

def dotInt (a b : List Int) : Int := dotIntAcc 0 a b

private theorem dotIntAcc_eq (acc : Int) (a b : List Int) :
    dotIntAcc acc a b = acc + dotIntAcc 0 a b := by
  induction a generalizing acc b with
  | nil => simp [dotIntAcc]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotIntAcc]
    | cons y ys =>
      simp only [dotIntAcc]
      rw [ih (acc + x * y) ys, ih (0 + x * y) ys]
      omega

/-- Safe element lookup for `List Int` / `List (List Int)`. -/
def listGetInt (xs : List Int) (i : Nat) : Int := xs.getD i 0

def matGetInt (A : List (List Int)) (i j : Nat) : Int :=
  listGetInt (A.getD i []) j

def pairToRat (p : Int × Int) : Rat := (p.1 : Rat) / (p.2 : Rat)

def matGetPair (A : List (List (Int × Int))) (i j : Nat) : Int × Int :=
  (A.getD i []).getD j (0, 1)

theorem dotInt_eq_sumRange (n : Nat) (a b : List Int) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (dotInt a b : Rat) = sumRange n (fun k => (listGetInt a k : Rat) * (listGetInt b k : Rat)) := by
  unfold dotInt
  have hshift : ∀ m (f : Nat → Rat),
      sumRange (m + 1) f = f 0 + sumRange m (fun k => f (k + 1)) := by
    intro m f
    induction m with
    | zero => simp [sumRange]; grind
    | succ m' ihm =>
      rw [sumRange_succ, ihm, sumRange_succ]; grind
  induction n generalizing a b with
  | zero =>
    cases a with
    | nil => cases b <;> simp [dotIntAcc, sumRange] at ha hb ⊢
    | cons _ _ => simp at ha
  | succ n ih =>
    cases a with
    | nil =>
      simp only [dotIntAcc]
      have hz : ∀ k, k < n + 1 → (listGetInt [] k : Rat) * (listGetInt b k : Rat) = 0 := by
        intro k _; simp [listGetInt]
      rw [sumRange_congr hz, sumRange_zero_fn]; rfl
    | cons x xs =>
      cases b with
      | nil =>
        simp only [dotIntAcc]
        have hz : ∀ k, k < n + 1 → (listGetInt (x :: xs) k : Rat) * (listGetInt [] k : Rat) = 0 := by
          intro k _; simp [listGetInt]
        rw [sumRange_congr hz, sumRange_zero_fn]; rfl
      | cons y ys =>
        have hxs : xs.length ≤ n := by simp at ha; omega
        have hys : ys.length ≤ n := by simp at hb; omega
        simp only [dotIntAcc, Int.zero_add]
        rw [dotIntAcc_eq (x * y) xs ys]
        have hcast : ((x * y + dotIntAcc 0 xs ys : Int) : Rat) =
            (x : Rat) * (y : Rat) + (dotIntAcc 0 xs ys : Rat) := by grind
        rw [hcast, ih xs ys hxs hys, hshift]
        simp only [listGetInt, List.getD_cons_zero, List.getD_cons_succ]

/-- Check all rows have exact length `n`. -/
def allRowLen {α : Type} (n : Nat) : List (List α) → Bool
  | [] => true
  | r :: rs => (r.length == n) && allRowLen n rs

/-- Check all rows have length `≤ n` (supports lower-triangular truncated factors `R`). -/
def allRowLenLe {α : Type} (n : Nat) : List (List α) → Bool
  | [] => true
  | r :: rs => decide (r.length ≤ n) && allRowLenLe n rs

theorem allRowLenLe_getD {α : Type} {n : Nat} {A : List (List α)}
    (h : allRowLenLe n A = true) (i : Nat) (hi : i < A.length) :
    (A.getD i []).length ≤ n := by
  induction A generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [allRowLenLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa [List.getD_cons_zero] using h.1
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih h.2 i' (by simp at hi; omega)

theorem allRowLen_getD {α : Type} {n : Nat} {A : List (List α)}
    (h : allRowLen n A = true) (i : Nat) (hi : i < A.length) :
    (A.getD i []).length = n := by
  induction A generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [allRowLen, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa [List.getD_cons_zero] using h.1
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih h.2 i' (by simp at hi; omega)

/-- Check exact symmetry `A[i][j] = A[j][i]` for all `i, j < n` via column extraction. -/
def colGet {α : Type} (dflt : α) (j : Nat) : List (List α) → List α
  | [] => []
  | r :: rs => r.getD j dflt :: colGet dflt j rs

theorem colGet_getD {α : Type} (dflt : α) (j i : Nat) (A : List (List α)) (hi : i < A.length) :
    (colGet dflt j A).getD i dflt = (A.getD i []).getD j dflt := by
  induction A generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => simp [colGet]
    | succ i' =>
      simp only [colGet, List.getD_cons_succ]
      exact ih i' (by simp at hi; omega)

def checkSymRows {α : Type} [BEq α] (dflt : α) (A : List (List α)) : Nat → List (List α) → Bool
  | _, [] => true
  | idx, r :: rs => (r == colGet dflt idx A) && checkSymRows dflt A (idx + 1) rs

private theorem list_beq_getD {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : (xs == ys) = true) (j : Nat) (dflt : α) :
    xs.getD j dflt = ys.getD j dflt := by
  have heq : xs = ys := eq_of_beq h
  rw [heq]

private theorem checkSymRows_sound {α : Type} [BEq α] [LawfulBEq α] (dflt : α)
    (A : List (List α)) (k : Nat) (rows : List (List α))
    (hrows : ∀ m, m < rows.length → rows.getD m [] = A.getD (k + m) [])
    (hchk : checkSymRows dflt A k rows = true) :
    ∀ m j, m < rows.length → j < A.length →
      (A.getD (k + m) []).getD j dflt = (A.getD j []).getD (k + m) dflt := by
  induction rows generalizing k with
  | nil => intro m _ hm; simp at hm
  | cons r rs ih =>
    simp only [checkSymRows, Bool.and_eq_true] at hchk
    intro m j hm hj
    cases m with
    | zero =>
      have hr : r = A.getD k [] := by simpa using hrows 0 (by simp)
      have hget := list_beq_getD hchk.1 j dflt
      rw [Nat.add_zero, ← hr, hget, colGet_getD dflt k j A hj]
    | succ m' =>
      have hrows' : ∀ t, t < rs.length → rs.getD t [] = A.getD (k + 1 + t) [] := by
        intro t ht
        have := hrows (t + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have := ih (k + 1) hrows' hchk.2 m' j (by simp at hm; omega) hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem checkSym_sound {α : Type} [BEq α] [LawfulBEq α] (dflt : α) (A : List (List α))
    (hchk : checkSymRows dflt A 0 A = true) :
    ∀ i j, i < A.length → j < A.length →
      (A.getD i []).getD j dflt = (A.getD j []).getD i dflt := by
  intro i j hi hj
  have := checkSymRows_sound dflt A 0 A (fun m _ => by simp) hchk i j hi hj
  simpa using this

/-- Row-wise strict diagonal dominance checker for uniform-denominator integer matrix `A / DEN`
    minus `(R R^T) / S^2`, working in pure `Int` with `hatE(i,j) = S^2 * A[i][j] - DEN * dot(R[i], R[j])`. -/
def checkDDRowIntAcc (DEN S2 : Int) (i j : Nat) (ri : List Int) (diagAcc offAcc : Int) :
    List Int → List (List Int) → Bool
  | [], [] => decide (offAcc < diagAcc)
  | aij :: as, rj :: rs =>
    let eij := S2 * aij - DEN * dotInt ri rj
    if j == i then
      checkDDRowIntAcc DEN S2 i (j + 1) ri eij offAcc as rs
    else
      checkDDRowIntAcc DEN S2 i (j + 1) ri diagAcc (offAcc + Int.ofNat eij.natAbs) as rs
  | _, _ => false

def checkDDMatIntRows (DEN S2 : Int) (R : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | i, ai :: ais, ri :: ris =>
    checkDDRowIntAcc DEN S2 i 0 ri 0 0 ai R && checkDDMatIntRows DEN S2 R (i + 1) ais ris
  | _, _, _ => false

/-- Fast kernel checker for uniform-denominator `M = (1 / DEN) * A` via `R R^T / S^2 + E`. -/
def checkCholeskyDDInt (n : Nat) (DEN S : Int) (A R : List (List Int)) : Bool :=
  decide (0 < DEN) && decide (0 < S) &&
  (A.length == n) && (R.length == n) &&
  allRowLen n A && allRowLenLe n R &&
  checkSymRows 0 A 0 A &&
  checkDDMatIntRows DEN (S * S) R 0 A R

private theorem checkDDRowIntAcc_spec (DEN S2 : Int) (n i : Nat) (ri : List Int)
    (aiFull : List Int) (RFull : List (List Int))
    (hLenA : aiFull.length = n) (hLenR : RFull.length = n)
    (j : Nat) (diagAcc offAcc : Int) (as : List Int) (rs : List (List Int))
    (hj : j ≤ n)
    (has : as = aiFull.drop j) (hrs : rs = RFull.drop j)
    (hdiag : diagAcc = if i < j then S2 * listGetInt aiFull i - DEN * dotInt ri (RFull.getD i []) else 0)
    (hoff : (offAcc : Rat) = sumRange j (fun k =>
      if k = i then 0 else ratAbs ((S2 * listGetInt aiFull k - DEN * dotInt ri (RFull.getD k []) : Int) : Rat)))
    (hchk : checkDDRowIntAcc DEN S2 i j ri diagAcc offAcc as rs = true) :
    sumRange n (fun k =>
      if k = i then 0 else ratAbs ((S2 * listGetInt aiFull k - DEN * dotInt ri (RFull.getD k []) : Int) : Rat)) <
      ((if i < n then S2 * listGetInt aiFull i - DEN * dotInt ri (RFull.getD i []) else 0 : Int) : Rat) := by
  induction as generalizing j diagAcc offAcc rs with
  | nil =>
    have hjn : j = n := by
      have : (aiFull.drop j).length = 0 := by rw [← has]; rfl
      simp [hLenA] at this; omega
    subst hjn
    have hrs_nil : rs = [] := by
      rw [hrs]; exact List.drop_eq_nil_of_le (by omega)
    subst hrs_nil
    simp only [checkDDRowIntAcc, decide_eq_true_eq] at hchk
    rw [← hoff, ← hdiag]
    have hlt : (offAcc : Rat) < (diagAcc : Rat) := by
      have hpos : 0 < diagAcc - offAcc := by omega
      have hrpos := rat_intCast_pos hpos
      have hsub : ((diagAcc - offAcc : Int) : Rat) = (diagAcc : Rat) - (offAcc : Rat) := by grind
      rw [hsub] at hrpos; grind
    exact hlt
  | cons aij as' ih =>
    have hjlt : j < n := by
      have : 0 < (aiFull.drop j).length := by rw [← has]; simp
      simp [hLenA] at this; omega
    have hdropA : aiFull.drop j = listGetInt aiFull j :: aiFull.drop (j + 1) := by
      have hget : aiFull[j]'(by omega) = listGetInt aiFull j := by
        unfold listGetInt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < aiFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    have hdropR : RFull.drop j = RFull.getD j [] :: RFull.drop (j + 1) := by
      have hget : RFull[j]'(by omega) = RFull.getD j [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < RFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    rw [hdropA] at has
    have haij : aij = listGetInt aiFull j := by cases has; rfl
    have has' : as' = aiFull.drop (j + 1) := by cases has; rfl
    rw [hdropR] at hrs
    cases rs with
    | nil => simp at hrs
    | cons rj rs' =>
      have hrj : rj = RFull.getD j [] := by cases hrs; rfl
      have hrs' : rs' = RFull.drop (j + 1) := by cases hrs; rfl
      simp only [checkDDRowIntAcc] at hchk
      split at hchk
      · rename_i hji_b
        have hji : j = i := by simpa [beq_iff_eq] using hji_b
        have hdiag' : S2 * aij - DEN * dotInt ri rj =
            if i < j + 1 then S2 * listGetInt aiFull i - DEN * dotInt ri (RFull.getD i []) else 0 := by
          subst hji; simp [haij, hrj]
        have hoff' : (offAcc : Rat) = sumRange (j + 1) (fun k =>
            if k = i then 0 else ratAbs ((S2 * listGetInt aiFull k - DEN * dotInt ri (RFull.getD k []) : Int) : Rat)) := by
          rw [sumRange_succ, ← hoff]; simp [hji]; grind
        exact ih (j + 1) _ offAcc rs' (by omega) has' hrs' hdiag' hoff' hchk
      · rename_i hji_b
        have hji : j ≠ i := by intro h; apply hji_b; simp [h]
        have hdiag' : diagAcc =
            if i < j + 1 then S2 * listGetInt aiFull i - DEN * dotInt ri (RFull.getD i []) else 0 := by
          rw [hdiag]
          by_cases hlt : i < j
          · have h1 : i < j + 1 := by omega
            simp [hlt, h1]
          · have h1 : ¬ (i < j + 1) := by omega
            simp [hlt, h1]
        have hoff' : ((offAcc + Int.ofNat (S2 * aij - DEN * dotInt ri rj).natAbs : Int) : Rat) =
            sumRange (j + 1) (fun k =>
              if k = i then 0 else ratAbs ((S2 * listGetInt aiFull k - DEN * dotInt ri (RFull.getD k []) : Int) : Rat)) := by
          rw [sumRange_succ, ← hoff]
          simp only [hji, ↓reduceIte, haij, hrj]
          have hcast : ((offAcc + Int.ofNat (S2 * listGetInt aiFull j - DEN * dotInt ri (RFull.getD j [])).natAbs : Int) : Rat) =
              (offAcc : Rat) + ((Int.ofNat (S2 * listGetInt aiFull j - DEN * dotInt ri (RFull.getD j [])).natAbs : Int) : Rat) := by grind
          rw [hcast, ratAbs_intCast]
        exact ih (j + 1) diagAcc _ rs' (by omega) has' hrs' hdiag' hoff' hchk

private theorem checkDDMatIntRows_spec (DEN S2 : Int) (n : Nat) (A R : List (List Int))
    (hLA : A.length = n) (hLR : R.length = n) (hRA : allRowLen n A = true)
    (k : Nat) (ais ris : List (List Int)) (hk : k ≤ n)
    (hais : ais = A.drop k) (hris : ris = R.drop k)
    (hchk : checkDDMatIntRows DEN S2 R k ais ris = true) :
    ∀ i, k ≤ i → i < n →
      sumRange n (fun j =>
        if j = i then 0 else ratAbs ((S2 * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat)) <
      ((S2 * matGetInt A i i - DEN * dotInt (R.getD i []) (R.getD i []) : Int) : Rat) := by
  induction ais generalizing k ris with
  | nil =>
    have hkn : k = n := by
      have : (A.drop k).length = 0 := by rw [← hais]; rfl
      simp [hLA] at this; omega
    intro i hki hin; omega
  | cons ai ais' ih =>
    have hklt : k < n := by
      have : 0 < (A.drop k).length := by rw [← hais]; simp
      simp [hLA] at this; omega
    have hdropA : A.drop k = A.getD k [] :: A.drop (k + 1) := by
      have hget : A[k]'(by omega) = A.getD k [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < A.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    have hdropR : R.drop k = R.getD k [] :: R.drop (k + 1) := by
      have hget : R[k]'(by omega) = R.getD k [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < R.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    rw [hdropA] at hais
    have hai : ai = A.getD k [] := by cases hais; rfl
    have hais' : ais' = A.drop (k + 1) := by cases hais; rfl
    rw [hdropR] at hris
    cases ris with
    | nil => simp at hris
    | cons ri ris' =>
      have hri : ri = R.getD k [] := by cases hris; rfl
      have hris' : ris' = R.drop (k + 1) := by cases hris; rfl
      simp only [checkDDMatIntRows, Bool.and_eq_true] at hchk
      intro i hki hin
      by_cases heq : i = k
      · subst heq
        have hlenAi : (A.getD i []).length = n := allRowLen_getD hRA i (by omega)
        have hrow := checkDDRowIntAcc_spec DEN S2 n i (R.getD i []) (A.getD i []) R hlenAi hLR 0 0 0
          (A.getD i []) R (Nat.zero_le n) (by simp) (by simp) (by simp) (by simp [sumRange])
          (by simpa [hai, hri] using hchk.1)
        simpa [matGetInt, hklt] using hrow
      · exact ih (k + 1) ris' (by omega) hais' hris' hchk.2 i (by omega) hin

/-- **THEOREM (Soundness of `checkCholeskyDDInt`):**
    If `checkCholeskyDDInt n DEN S A R = true`, then `(1 / DEN) * A` is strictly positive definite over `ℚ`. -/
theorem checkCholeskyDDInt_sound (n : Nat) (DEN S : Int) (A R : List (List Int))
    (hchk : checkCholeskyDDInt n DEN S A R = true) (v : Nat → Rat) :
    0 ≤ quadFormFn n (fun i j => (matGetInt A i j : Rat) / (DEN : Rat)) v ∧
    ((∃ k, k < n ∧ v k ≠ 0) → 0 < quadFormFn n (fun i j => (matGetInt A i j : Rat) / (DEN : Rat)) v) := by
  simp only [checkCholeskyDDInt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hDEN, hS⟩, hLA⟩, hLR⟩, hRA⟩, hRR⟩, hSym⟩, hDD⟩
  have hDEN_r : (0 : Rat) < (DEN : Rat) := rat_intCast_pos hDEN
  have hS_r : (0 : Rat) < (S : Rat) := rat_intCast_pos hS
  have hDS2_r : (0 : Rat) < (DEN : Rat) * ((S : Rat) * (S : Rat)) :=
    rat_mul_pos hDEN_r (rat_mul_pos hS_r hS_r)
  have hsym_fn : ∀ i j, i < n → j < n →
      (matGetInt A i j : Rat) / (DEN : Rat) = (matGetInt A j i : Rat) / (DEN : Rat) := by
    intro i j hi hj
    have hs := checkSym_sound 0 A hSym i j (by omega) (by omega)
    unfold matGetInt listGetInt
    rw [hs]
  have hdd_all := checkDDMatIntRows_spec DEN (S * S) n A R hLA hLR hRA 0 A R (Nat.zero_le n)
    (by simp) (by simp) hDD
  have hE_eq : ∀ i j, i < n → j < n →
      (matGetInt A i j : Rat) / (DEN : Rat) -
        (1 / ((S : Rat) * (S : Rat))) * sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)) =
      (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) /
        ((DEN : Rat) * ((S : Rat) * (S : Rat))) := by
    intro i j hi hj
    have hri := allRowLenLe_getD hRR i (by omega)
    have hrj := allRowLenLe_getD hRR j (by omega)
    have hdot := dotInt_eq_sumRange n (R.getD i []) (R.getD j []) hri hrj
    have hdot_m : (dotInt (R.getD i []) (R.getD j []) : Rat) =
        sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)) := by
      simpa [matGetInt] using hdot
    rw [← hdot_m]
    have hnum : (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) =
        ((S : Rat) * (S : Rat)) * (matGetInt A i j : Rat) -
          (DEN : Rat) * (dotInt (R.getD i []) (R.getD j []) : Rat) := by grind
    rw [hnum]
    have hDne : (DEN : Rat) ≠ 0 := by grind
    have hSne : (S : Rat) * (S : Rat) ≠ 0 := by have := rat_mul_pos hS_r hS_r; grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hinv_mul : ((DEN : Rat) * ((S : Rat) * (S : Rat)))⁻¹ = (DEN : Rat)⁻¹ * ((S : Rat) * (S : Rat))⁻¹ := by
      have hprod : ((DEN : Rat) * ((S : Rat) * (S : Rat))) * ((DEN : Rat)⁻¹ * ((S : Rat) * (S : Rat))⁻¹) = 1 := by
        have h1 : ((DEN : Rat) * ((S : Rat) * (S : Rat))) * ((DEN : Rat)⁻¹ * ((S : Rat) * (S : Rat))⁻¹) =
            ((DEN : Rat) * (DEN : Rat)⁻¹) * (((S : Rat) * (S : Rat)) * ((S : Rat) * (S : Rat))⁻¹) := by grind
        rw [h1, Rat.mul_inv_cancel _ hDne, Rat.mul_inv_cancel _ hSne]; grind
      have hne0 : (DEN : Rat) * ((S : Rat) * (S : Rat)) ≠ 0 := by grind
      have h2 := congrArg (fun x => ((DEN : Rat) * ((S : Rat) * (S : Rat)))⁻¹ * x) hprod
      have h3 : ((DEN : Rat) * ((S : Rat) * (S : Rat)))⁻¹ *
          (((DEN : Rat) * ((S : Rat) * (S : Rat))) * ((DEN : Rat)⁻¹ * ((S : Rat) * (S : Rat))⁻¹)) =
          (((DEN : Rat) * ((S : Rat) * (S : Rat)))⁻¹ * ((DEN : Rat) * ((S : Rat) * (S : Rat)))) *
          ((DEN : Rat)⁻¹ * ((S : Rat) * (S : Rat))⁻¹) := by grind
      rw [h3, Rat.inv_mul_cancel _ hne0] at h2
      grind
    rw [hinv_mul]
    have hcancel1 : ((S : Rat) * (S : Rat)) * ((S : Rat) * (S : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hSne
    have hcancel2 : (DEN : Rat) * (DEN : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hDne
    grind
  apply choleskyDD_quadForm_sound n (S : Rat) hS_r
    (fun i j => (matGetInt A i j : Rat) / (DEN : Rat))
    (fun i j => (matGetInt R i j : Rat)) hsym_fn
  intro i hi
  rw [hE_eq i i hi hi]
  have hsum_eq : sumRange n (fun j => if j = i then 0 else
        ratAbs ((matGetInt A i j : Rat) / (DEN : Rat) -
          (1 / ((S : Rat) * (S : Rat))) * sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)))) =
      (sumRange n (fun j => if j = i then 0 else
        ratAbs (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat))) /
        ((DEN : Rat) * ((S : Rat) * (S : Rat))) := by
    rw [show (sumRange n fun j => if j = i then (0 : Rat) else
        ratAbs (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat)) /
        ((DEN : Rat) * ((S : Rat) * (S : Rat))) =
        (sumRange n fun j => if j = i then (0 : Rat) else
        ratAbs (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat)) *
        ((DEN : Rat) * ((S : Rat) * (S : Rat)))⁻¹ by rw [Rat.div_def], ← sumRange_mul_right]
    apply sumRange_congr; intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]; rw [hE_eq i j hi hj, ratAbs_div_pos hDS2_r, Rat.div_def]
  rw [hsum_eq]
  have hlt := hdd_all i (Nat.zero_le i) hi
  rw [Rat.div_def, Rat.div_def]
  have hinv_pos := rat_inv_pos hDS2_r
  have hdiff : 0 < (((S * S) * matGetInt A i i - DEN * dotInt (R.getD i []) (R.getD i []) : Int) : Rat) -
      sumRange n (fun j => if j = i then 0 else
        ratAbs (((S * S) * matGetInt A i j - DEN * dotInt (R.getD i []) (R.getD j []) : Int) : Rat)) := by grind
  have hm := rat_mul_pos hdiff hinv_pos
  grind

/-- Exact rational-pair row dominance checker for general `(num, den)` matrices `M` (`S2_rat`). -/
def qAddPos (a b : Int × Int) : Int × Int :=
  if a.2 == b.2 then (a.1 + b.1, a.2) else (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private theorem qAddPos_sound (a b : Int × Int) (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (qAddPos a b).2 ∧ pairToRat (qAddPos a b) = pairToRat a + pairToRat b := by
  unfold qAddPos pairToRat
  split
  · rename_i heq
    have h2 : a.2 = b.2 := eq_of_beq heq
    refine ⟨by rw [h2]; exact hb, ?_⟩
    simp only [h2]; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  · have hmul_pos : 0 < a.2 * b.2 := Int.mul_pos ha hb
    refine ⟨hmul_pos, ?_⟩
    have ha_r : (a.2 : Rat) ≠ 0 := by have := rat_intCast_pos ha; grind
    have hb_r : (b.2 : Rat) ≠ 0 := by have := rat_intCast_pos hb; grind
    have hab_r : (a.2 : Rat) * (b.2 : Rat) ≠ 0 := by
      have := rat_mul_pos (rat_intCast_pos ha) (rat_intCast_pos hb); grind
    have hinv : ((a.2 : Rat) * (b.2 : Rat))⁻¹ = (a.2 : Rat)⁻¹ * (b.2 : Rat)⁻¹ := by
      have h1 : ((a.2 : Rat) * (b.2 : Rat)) * ((a.2 : Rat)⁻¹ * (b.2 : Rat)⁻¹) = 1 := by
        have : ((a.2 : Rat) * (b.2 : Rat)) * ((a.2 : Rat)⁻¹ * (b.2 : Rat)⁻¹) =
            ((a.2 : Rat) * (a.2 : Rat)⁻¹) * ((b.2 : Rat) * (b.2 : Rat)⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel _ ha_r, Rat.mul_inv_cancel _ hb_r]; grind
      have h2 := congrArg (fun x => ((a.2 : Rat) * (b.2 : Rat))⁻¹ * x) h1
      have h3 : ((a.2 : Rat) * (b.2 : Rat))⁻¹ * (((a.2 : Rat) * (b.2 : Rat)) * ((a.2 : Rat)⁻¹ * (b.2 : Rat)⁻¹)) =
          (((a.2 : Rat) * (b.2 : Rat))⁻¹ * ((a.2 : Rat) * (b.2 : Rat))) * ((a.2 : Rat)⁻¹ * (b.2 : Rat)⁻¹) := by grind
      rw [h3, Rat.inv_mul_cancel _ hab_r] at h2; grind
    have hcastN : ((a.1 * b.2 + b.1 * a.2 : Int) : Rat) = (a.1 : Rat) * (b.2 : Rat) + (b.1 : Rat) * (a.2 : Rat) := by grind
    have hcastD : ((a.2 * b.2 : Int) : Rat) = (a.2 : Rat) * (b.2 : Rat) := by grind
    change ((a.1 * b.2 + b.1 * a.2 : Int) : Rat) / ((a.2 * b.2 : Int) : Rat) =
        (a.1 : Rat) / (a.2 : Rat) + (b.1 : Rat) / (b.2 : Rat)
    rw [hcastN, hcastD, Rat.div_def, Rat.div_def, Rat.div_def, hinv]
    have hc1 : (a.2 : Rat) * (a.2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ ha_r
    have hc2 : (b.2 : Rat) * (b.2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hb_r
    grind

def checkDDRowRatAcc (S2 : Int) (i j : Nat) (ri : List Int) (diagAcc offAcc : Int × Int) :
    List (Int × Int) → List (List Int) → Bool
  | [], [] => decide (0 < diagAcc.2) && decide (0 < offAcc.2) && decide (offAcc.1 * diagAcc.2 < diagAcc.1 * offAcc.2)
  | (num, den) :: ps, rj :: rs =>
    if decide (0 < den) then
      let eNum := S2 * num - den * dotInt ri rj
      if j == i then
        checkDDRowRatAcc S2 i (j + 1) ri (eNum, den) offAcc ps rs
      else
        checkDDRowRatAcc S2 i (j + 1) ri diagAcc (qAddPos offAcc (Int.ofNat eNum.natAbs, den)) ps rs
    else false
  | _, _ => false

def checkDDMatRatRows (S2 : Int) (R : List (List Int)) :
    Nat → List (List (Int × Int)) → List (List Int) → Bool
  | _, [], [] => true
  | i, mi :: mis, ri :: ris =>
    checkDDRowRatAcc S2 i 0 ri (0, 1) (0, 1) mi R && checkDDMatRatRows S2 R (i + 1) mis ris
  | _, _, _ => false

/-- Fast kernel checker for general rational-pair matrix `M` (`S2_rat`) via `R R^T / S^2 + E`. -/
def checkCholeskyDDRat (n : Nat) (S : Int) (M : List (List (Int × Int))) (R : List (List Int)) : Bool :=
  decide (0 < S) &&
  (M.length == n) && (R.length == n) &&
  allRowLen n M && allRowLenLe n R &&
  checkSymRows (0, 1) M 0 M &&
  checkDDMatRatRows (S * S) R 0 M R

private theorem checkDDRowRatAcc_spec (S2 : Int) (n i : Nat) (ri : List Int)
    (miFull : List (Int × Int)) (RFull : List (List Int))
    (hLenM : miFull.length = n) (hLenR : RFull.length = n)
    (j : Nat) (diagAcc offAcc : Int × Int) (ps : List (Int × Int)) (rs : List (List Int))
    (hj : j ≤ n) (hps : ps = miFull.drop j) (hrs : rs = RFull.drop j)
    (hdPos : 0 < diagAcc.2) (hoPos : 0 < offAcc.2)
    (hdiag : pairToRat diagAcc =
      if i < j then
        let p := miFull.getD i (0, 1)
        ((S2 * p.1 - p.2 * dotInt ri (RFull.getD i []) : Int) : Rat) / (p.2 : Rat)
      else 0)
    (hoff : pairToRat offAcc = sumRange j (fun k =>
      if k = i then 0 else
        let p := miFull.getD k (0, 1)
        ratAbs (((S2 * p.1 - p.2 * dotInt ri (RFull.getD k []) : Int) : Rat) / (p.2 : Rat))))
    (hchk : checkDDRowRatAcc S2 i j ri diagAcc offAcc ps rs = true) :
    sumRange n (fun k =>
      if k = i then 0 else
        let p := miFull.getD k (0, 1)
        ratAbs (((S2 * p.1 - p.2 * dotInt ri (RFull.getD k []) : Int) : Rat) / (p.2 : Rat))) <
      (if i < n then
        let p := miFull.getD i (0, 1)
        ((S2 * p.1 - p.2 * dotInt ri (RFull.getD i []) : Int) : Rat) / (p.2 : Rat)
       else 0) := by
  induction ps generalizing j diagAcc offAcc rs with
  | nil =>
    have hjn : j = n := by
      have : (miFull.drop j).length = 0 := by rw [← hps]; rfl
      simp [hLenM] at this; omega
    subst hjn
    have hrs_nil : rs = [] := by
      rw [hrs]; exact List.drop_eq_nil_of_le (by omega)
    subst hrs_nil
    simp only [checkDDRowRatAcc, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rw [← hoff, ← hdiag]
    unfold pairToRat
    have hd_r : (0 : Rat) < (diagAcc.2 : Rat) := rat_intCast_pos hchk.1.1
    have ho_r : (0 : Rat) < (offAcc.2 : Rat) := rat_intCast_pos hchk.1.2
    have hdiff : 0 < diagAcc.1 * offAcc.2 - offAcc.1 * diagAcc.2 := by omega
    have hdiff_r := rat_intCast_pos hdiff
    have hcast : ((diagAcc.1 * offAcc.2 - offAcc.1 * diagAcc.2 : Int) : Rat) =
        (diagAcc.1 : Rat) * (offAcc.2 : Rat) - (offAcc.1 : Rat) * (diagAcc.2 : Rat) := by grind
    rw [hcast] at hdiff_r
    have hprod_pos := rat_mul_pos hd_r ho_r
    apply rat_lt_of_mul_pos_lt hprod_pos
    have hdne : (diagAcc.2 : Rat) ≠ 0 := by grind
    have hone : (offAcc.2 : Rat) ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def]
    have h1 : ((diagAcc.2 : Rat) * (offAcc.2 : Rat)) * ((offAcc.1 : Rat) * (offAcc.2 : Rat)⁻¹) =
        (offAcc.1 : Rat) * (diagAcc.2 : Rat) * ((offAcc.2 : Rat) * (offAcc.2 : Rat)⁻¹) := by grind
    have h2 : ((diagAcc.2 : Rat) * (offAcc.2 : Rat)) * ((diagAcc.1 : Rat) * (diagAcc.2 : Rat)⁻¹) =
        (diagAcc.1 : Rat) * (offAcc.2 : Rat) * ((diagAcc.2 : Rat) * (diagAcc.2 : Rat)⁻¹) := by grind
    rw [h1, h2, Rat.mul_inv_cancel _ hone, Rat.mul_inv_cancel _ hdne]; grind
  | cons p ps' ih =>
    rcases p with ⟨num, den⟩
    have hjlt : j < n := by
      have : 0 < (miFull.drop j).length := by rw [← hps]; simp
      simp [hLenM] at this; omega
    have hdropM : miFull.drop j = miFull.getD j (0, 1) :: miFull.drop (j + 1) := by
      have hget : miFull[j]'(by omega) = miFull.getD j (0, 1) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < miFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    have hdropR : RFull.drop j = RFull.getD j [] :: RFull.drop (j + 1) := by
      have hget : RFull[j]'(by omega) = RFull.getD j [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < RFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    rw [hdropM] at hps
    have hpj : (num, den) = miFull.getD j (0, 1) := (List.cons.inj hps).1
    have hps' : ps' = miFull.drop (j + 1) := (List.cons.inj hps).2
    rw [hdropR] at hrs
    cases rs with
    | nil => simp at hrs
    | cons rj rs' =>
      have hrj : rj = RFull.getD j [] := by cases hrs; rfl
      have hrs' : rs' = RFull.drop (j + 1) := by cases hrs; rfl
      simp only [checkDDRowRatAcc] at hchk
      split at hchk
      · rename_i hden_b
        have hden : 0 < den := of_decide_eq_true hden_b
        split at hchk
        · rename_i hji_b
          have hji : j = i := by simpa [beq_iff_eq] using hji_b
          have hdiag' : pairToRat (S2 * num - den * dotInt ri rj, den) =
              if i < j + 1 then
                let q := miFull.getD i (0, 1)
                ((S2 * q.1 - q.2 * dotInt ri (RFull.getD i []) : Int) : Rat) / (q.2 : Rat)
              else 0 := by
            subst hji; rw [← hpj, hrj]; simp [pairToRat]
          have hoff' : pairToRat offAcc = sumRange (j + 1) (fun k =>
              if k = i then 0 else
                let q := miFull.getD k (0, 1)
                ratAbs (((S2 * q.1 - q.2 * dotInt ri (RFull.getD k []) : Int) : Rat) / (q.2 : Rat))) := by
            rw [sumRange_succ, ← hoff]; simp [hji]; grind
          exact ih (j + 1) _ offAcc rs' (by omega) hps' hrs' hden hoPos hdiag' hoff' hchk
        · rename_i hji_b
          have hji : j ≠ i := by intro h; apply hji_b; simp [h]
          have ⟨hnewPos, hnewVal⟩ := qAddPos_sound offAcc (Int.ofNat (S2 * num - den * dotInt ri rj).natAbs, den) hoPos hden
          have hdiag' : pairToRat diagAcc =
              if i < j + 1 then
                let q := miFull.getD i (0, 1)
                ((S2 * q.1 - q.2 * dotInt ri (RFull.getD i []) : Int) : Rat) / (q.2 : Rat)
              else 0 := by
            rw [hdiag]
            by_cases hlt : i < j
            · have h1 : i < j + 1 := by omega
              simp only [hlt, h1, ↓reduceIte]
            · have h1 : ¬ (i < j + 1) := by omega
              simp only [hlt, h1, ↓reduceIte]
          have hoff' : pairToRat (qAddPos offAcc (Int.ofNat (S2 * num - den * dotInt ri rj).natAbs, den)) =
              sumRange (j + 1) (fun k =>
                if k = i then 0 else
                  let q := miFull.getD k (0, 1)
                  ratAbs (((S2 * q.1 - q.2 * dotInt ri (RFull.getD k []) : Int) : Rat) / (q.2 : Rat))) := by
            rw [sumRange_succ, hnewVal, ← hoff]
            simp only [hji, ↓reduceIte, ← hpj, hrj]
            have hden_r := rat_intCast_pos hden
            rw [ratAbs_div_pos hden_r]
            unfold pairToRat
            rw [ratAbs_intCast]
          exact ih (j + 1) diagAcc _ rs' (by omega) hps' hrs' hdPos hnewPos hdiag' hoff' hchk
      · simp at hchk

private theorem checkDDRowRatAcc_dens_pos (S2 : Int) (n i : Nat) (ri : List Int)
    (miFull : List (Int × Int)) (RFull : List (List Int))
    (hLenM : miFull.length = n) (hLenR : RFull.length = n)
    (j : Nat) (diagAcc offAcc : Int × Int) (ps : List (Int × Int)) (rs : List (List Int))
    (hj : j ≤ n) (hps : ps = miFull.drop j) (hrs : rs = RFull.drop j)
    (hchk : checkDDRowRatAcc S2 i j ri diagAcc offAcc ps rs = true) :
    ∀ k, j ≤ k → k < n → 0 < (miFull.getD k (0, 1)).2 := by
  induction ps generalizing j diagAcc offAcc rs with
  | nil =>
    have hjn : j = n := by
      have : (miFull.drop j).length = 0 := by rw [← hps]; rfl
      simp [hLenM] at this; omega
    intro k hjk hkn; omega
  | cons p ps' ih =>
    rcases p with ⟨num, den⟩
    have hjlt : j < n := by
      have : 0 < (miFull.drop j).length := by rw [← hps]; simp
      simp [hLenM] at this; omega
    have hdropM : miFull.drop j = miFull.getD j (0, 1) :: miFull.drop (j + 1) := by
      have hget : miFull[j]'(by omega) = miFull.getD j (0, 1) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < miFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    have hdropR : RFull.drop j = RFull.getD j [] :: RFull.drop (j + 1) := by
      have hget : RFull[j]'(by omega) = RFull.getD j [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < RFull.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    rw [hdropM] at hps
    have hpj : (num, den) = miFull.getD j (0, 1) := (List.cons.inj hps).1
    have hps' : ps' = miFull.drop (j + 1) := (List.cons.inj hps).2
    rw [hdropR] at hrs
    cases rs with
    | nil => simp at hrs
    | cons rj rs' =>
      have hrs' : rs' = RFull.drop (j + 1) := by cases hrs; rfl
      simp only [checkDDRowRatAcc] at hchk
      split at hchk
      · rename_i hden_b
        have hden : 0 < den := of_decide_eq_true hden_b
        intro k hjk hkn
        by_cases heq : k = j
        · subst heq; rw [← hpj]; exact hden
        · split at hchk
          · exact ih (j + 1) _ offAcc rs' (by omega) hps' hrs' hchk k (by omega) hkn
          · exact ih (j + 1) diagAcc _ rs' (by omega) hps' hrs' hchk k (by omega) hkn
      · simp at hchk

private theorem checkDDMatRatRows_spec (S2 : Int) (n : Nat)
    (M : List (List (Int × Int))) (R : List (List Int))
    (hLM : M.length = n) (hLR : R.length = n) (hRM : allRowLen n M = true)
    (k : Nat) (mis : List (List (Int × Int))) (ris : List (List Int)) (hk : k ≤ n)
    (hmis : mis = M.drop k) (hris : ris = R.drop k)
    (hchk : checkDDMatRatRows S2 R k mis ris = true) :
    ∀ i, k ≤ i → i < n →
      (∀ j, j < n → 0 < (matGetPair M i j).2) ∧
      sumRange n (fun j =>
        if j = i then 0 else
          let p := matGetPair M i j
          ratAbs (((S2 * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat))) <
        (let p := matGetPair M i i
         ((S2 * p.1 - p.2 * dotInt (R.getD i []) (R.getD i []) : Int) : Rat) / (p.2 : Rat)) := by
  induction mis generalizing k ris with
  | nil =>
    have hkn : k = n := by
      have : (M.drop k).length = 0 := by rw [← hmis]; rfl
      simp [hLM] at this; omega
    intro i hki hin; omega
  | cons mi mis' ih =>
    have hklt : k < n := by
      have : 0 < (M.drop k).length := by rw [← hmis]; simp
      simp [hLM] at this; omega
    have hdropM : M.drop k = M.getD k [] :: M.drop (k + 1) := by
      have hget : M[k]'(by omega) = M.getD k [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < M.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    have hdropR : R.drop k = R.getD k [] :: R.drop (k + 1) := by
      have hget : R[k]'(by omega) = R.getD k [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < R.length)]
      rw [← hget, List.drop_eq_getElem_cons (by omega)]
    rw [hdropM] at hmis
    have hmi : mi = M.getD k [] := by cases hmis; rfl
    have hmis' : mis' = M.drop (k + 1) := by cases hmis; rfl
    rw [hdropR] at hris
    cases ris with
    | nil => simp at hris
    | cons ri ris' =>
      have hri : ri = R.getD k [] := by cases hris; rfl
      have hris' : ris' = R.drop (k + 1) := by cases hris; rfl
      simp only [checkDDMatRatRows, Bool.and_eq_true] at hchk
      intro i hki hin
      by_cases heq : i = k
      · subst heq
        have hlenMi : (M.getD i []).length = n := allRowLen_getD hRM i (by omega)
        have h1 : checkDDRowRatAcc S2 i 0 (R.getD i []) (0, 1) (0, 1) (M.getD i []) R = true := by
          simpa [hmi, hri] using hchk.1
        have hdens := checkDDRowRatAcc_dens_pos S2 n i (R.getD i []) (M.getD i []) R hlenMi hLR
          0 (0, 1) (0, 1) (M.getD i []) R (Nat.zero_le n) (by simp) (by simp) h1
        have hrow := checkDDRowRatAcc_spec S2 n i (R.getD i []) (M.getD i []) R hlenMi hLR
          0 (0, 1) (0, 1) (M.getD i []) R (Nat.zero_le n) (by simp) (by simp) (by decide) (by decide)
          (by simp [pairToRat]; grind) (by simp [pairToRat, sumRange]; grind) h1
        exact ⟨fun j hj => hdens j (Nat.zero_le j) hj, by simpa [matGetPair, hklt] using hrow⟩
      · exact ih (k + 1) ris' (by omega) hmis' hris' hchk.2 i (by omega) hin

/-- **THEOREM (Soundness of `checkCholeskyDDRat`):**
    If `checkCholeskyDDRat n S M R = true`, then `M` is strictly positive definite over `ℚ`. -/
theorem checkCholeskyDDRat_sound (n : Nat) (S : Int) (M : List (List (Int × Int))) (R : List (List Int))
    (hchk : checkCholeskyDDRat n S M R = true) (v : Nat → Rat) :
    0 ≤ quadFormFn n (fun i j => pairToRat (matGetPair M i j)) v ∧
    ((∃ k, k < n ∧ v k ≠ 0) → 0 < quadFormFn n (fun i j => pairToRat (matGetPair M i j)) v) := by
  simp only [checkCholeskyDDRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hS, hLM⟩, hLR⟩, hRM⟩, hRR⟩, hSym⟩, hDD⟩
  have hS_r : (0 : Rat) < (S : Rat) := rat_intCast_pos hS
  have hS2_r : (0 : Rat) < (S : Rat) * (S : Rat) := rat_mul_pos hS_r hS_r
  have hsym_fn : ∀ i j, i < n → j < n →
      pairToRat (matGetPair M i j) = pairToRat (matGetPair M j i) := by
    intro i j hi hj
    have hs := checkSym_sound (0, 1) M hSym i j (by omega) (by omega)
    unfold matGetPair; rw [hs]
  have hdd_all := checkDDMatRatRows_spec (S * S) n M R hLM hLR hRM 0 M R (Nat.zero_le n)
    (by simp) (by simp) hDD
  have hE_eq : ∀ i j, i < n → j < n →
      pairToRat (matGetPair M i j) -
        (1 / ((S : Rat) * (S : Rat))) * sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)) =
      (let p := matGetPair M i j
       (((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat)) /
        ((S : Rat) * (S : Rat)) := by
    intro i j hi hj
    have hri := allRowLenLe_getD hRR i (by omega)
    have hrj := allRowLenLe_getD hRR j (by omega)
    have hdot := dotInt_eq_sumRange n (R.getD i []) (R.getD j []) hri hrj
    have hdot_m : (dotInt (R.getD i []) (R.getD j []) : Rat) =
        sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)) := by
      simpa [matGetInt] using hdot
    rw [← hdot_m]
    have hp2 : 0 < (matGetPair M i j).2 := (hdd_all i (Nat.zero_le i) hi).1 j hj
    have hp2_r : (0 : Rat) < ((matGetPair M i j).2 : Rat) := rat_intCast_pos hp2
    have hp2_ne : ((matGetPair M i j).2 : Rat) ≠ 0 := by grind
    have hS2_ne : (S : Rat) * (S : Rat) ≠ 0 := by grind
    unfold pairToRat
    have hnum : (((S * S) * (matGetPair M i j).1 - (matGetPair M i j).2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) =
        ((S : Rat) * (S : Rat)) * ((matGetPair M i j).1 : Rat) -
          ((matGetPair M i j).2 : Rat) * (dotInt (R.getD i []) (R.getD j []) : Rat) := by grind
    simp only
    rw [hnum, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
    have hc1 : ((S : Rat) * (S : Rat)) * ((S : Rat) * (S : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hS2_ne
    have hc2 : ((matGetPair M i j).2 : Rat) * ((matGetPair M i j).2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hp2_ne
    grind
  apply choleskyDD_quadForm_sound n (S : Rat) hS_r
    (fun i j => pairToRat (matGetPair M i j))
    (fun i j => (matGetInt R i j : Rat)) hsym_fn
  intro i hi
  rw [hE_eq i i hi hi]
  have hsum_eq : sumRange n (fun j => if j = i then 0 else
        ratAbs (pairToRat (matGetPair M i j) -
          (1 / ((S : Rat) * (S : Rat))) * sumRange n (fun k => (matGetInt R i k : Rat) * (matGetInt R j k : Rat)))) =
      (sumRange n (fun j => if j = i then 0 else
        let p := matGetPair M i j
        ratAbs ((((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat)))) /
        ((S : Rat) * (S : Rat)) := by
    rw [show (sumRange n fun j => if j = i then (0 : Rat) else
        let p := matGetPair M i j
        ratAbs ((((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat))) /
        ((S : Rat) * (S : Rat)) =
        (sumRange n fun j => if j = i then (0 : Rat) else
        let p := matGetPair M i j
        ratAbs ((((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat))) *
        ((S : Rat) * (S : Rat))⁻¹ by rw [Rat.div_def], ← sumRange_mul_right]
    apply sumRange_congr; intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]; rw [hE_eq i j hi hj, ratAbs_div_pos hS2_r, Rat.div_def]
  rw [hsum_eq]
  have hlt := (hdd_all i (Nat.zero_le i) hi).2
  rw [Rat.div_def, Rat.div_def]
  have hinv_pos := rat_inv_pos hS2_r
  have hdiff : 0 <
      (let p := matGetPair M i i
       (((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD i []) : Int) : Rat) / (p.2 : Rat)) -
      sumRange n (fun j => if j = i then 0 else
        let p := matGetPair M i j
        ratAbs ((((S * S) * p.1 - p.2 * dotInt (R.getD i []) (R.getD j []) : Int) : Rat) / (p.2 : Rat))) := by
    grind
  have hm := rat_mul_pos hdiff hinv_pos
  grind

/-! ## 4. Exact Tail-SOS Non-Positivity & Polynomial Zero-Sum Checker -/

/-- If `P + (r2 - R2) * q1 + q2 = 0` with `r2 ≥ R2`, `q1 ≥ 0`, `q2 ≥ 0`, then `P ≤ 0`. -/
theorem tail_sos_nonpos {P r2 R2 q1 q2 : Rat}
    (hid : P + (r2 - R2) * q1 + q2 = 0) (hr : R2 ≤ r2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    P ≤ 0 := by
  have h1 : 0 ≤ (r2 - R2) * q1 := Rat.mul_nonneg (by grind) hq1
  grind

/-- Strict version: if `q2 > 0`, then `P < 0`. -/
theorem tail_sos_neg {P r2 R2 q1 q2 : Rat}
    (hid : P + (r2 - R2) * q1 + q2 = 0) (hr : R2 ≤ r2) (hq1 : 0 ≤ q1) (hq2 : 0 < q2) :
    P < 0 := by
  have h1 : 0 ≤ (r2 - R2) * q1 := Rat.mul_nonneg (by grind) hq1
  grind

/-- Evaluate a coefficient list of rational pairs against any basis function `B : Nat → Rat`. -/
def evalPolyPairs (B : Nat → Rat) : Nat → List (Int × Int) → Rat
  | _, [] => 0
  | k, p :: ps => pairToRat p * B k + evalPolyPairs B (k + 1) ps

/-- Exact integer cross-multiplication check that `a + b + c = 0` with positive denominators. -/
def checkPairTripleZero (a b c : Int × Int) : Bool :=
  decide (0 < a.2) && decide (0 < b.2) && decide (0 < c.2) &&
  decide (a.1 * b.2 * c.2 + b.1 * a.2 * c.2 + c.1 * a.2 * b.2 = 0)

def checkPolySumZero : List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | [], [], [] => true
  | a :: as, b :: bs, c :: cs => checkPairTripleZero a b c && checkPolySumZero as bs cs
  | _, _, _ => false

private theorem checkPairTripleZero_sound (a b c : Int × Int)
    (h : checkPairTripleZero a b c = true) :
    pairToRat a + pairToRat b + pairToRat c = 0 := by
  simp only [checkPairTripleZero, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hsum⟩
  have ha_ne : (a.2 : Rat) ≠ 0 := by have := rat_intCast_pos ha; grind
  have hb_ne : (b.2 : Rat) ≠ 0 := by have := rat_intCast_pos hb; grind
  have hc_ne : (c.2 : Rat) ≠ 0 := by have := rat_intCast_pos hc; grind
  have hprod_ne : (a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat) ≠ 0 := by
    have := rat_mul_pos (rat_mul_pos (rat_intCast_pos ha) (rat_intCast_pos hb)) (rat_intCast_pos hc); grind
  have hsum_r : (a.1 : Rat) * (b.2 : Rat) * (c.2 : Rat) +
      (b.1 : Rat) * (a.2 : Rat) * (c.2 : Rat) +
      (c.1 : Rat) * (a.2 : Rat) * (b.2 : Rat) = 0 := by
    have hcast : ((a.1 * b.2 * c.2 + b.1 * a.2 * c.2 + c.1 * a.2 * b.2 : Int) : Rat) =
        (a.1 : Rat) * (b.2 : Rat) * (c.2 : Rat) +
        (b.1 : Rat) * (a.2 : Rat) * (c.2 : Rat) +
        (c.1 : Rat) * (a.2 : Rat) * (b.2 : Rat) := by grind
    rw [← hcast, hsum]; rfl
  unfold pairToRat
  have hmul : ((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat)) *
      ((a.1 : Rat) / (a.2 : Rat) + (b.1 : Rat) / (b.2 : Rat) + (c.1 : Rat) / (c.2 : Rat)) = 0 := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have h1 : (a.2 : Rat) * (a.2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ ha_ne
    have h2 : (b.2 : Rat) * (b.2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hb_ne
    have h3 : (c.2 : Rat) * (c.2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hc_ne
    have hexp : ((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat)) *
        ((a.1 : Rat) * (a.2 : Rat)⁻¹ + (b.1 : Rat) * (b.2 : Rat)⁻¹ + (c.1 : Rat) * (c.2 : Rat)⁻¹) =
        ((a.1 : Rat) * (b.2 : Rat) * (c.2 : Rat)) * ((a.2 : Rat) * (a.2 : Rat)⁻¹) +
        ((b.1 : Rat) * (a.2 : Rat) * (c.2 : Rat)) * ((b.2 : Rat) * (b.2 : Rat)⁻¹) +
        ((c.1 : Rat) * (a.2 : Rat) * (b.2 : Rat)) * ((c.2 : Rat) * (c.2 : Rat)⁻¹) := by grind
    rw [hexp, h1, h2, h3]; grind
  have hfin := congrArg (fun x => ((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat))⁻¹ * x) hmul
  have hassoc : ((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat))⁻¹ *
      (((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat)) *
        ((a.1 : Rat) / (a.2 : Rat) + (b.1 : Rat) / (b.2 : Rat) + (c.1 : Rat) / (c.2 : Rat))) =
      (((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat))⁻¹ * ((a.2 : Rat) * (b.2 : Rat) * (c.2 : Rat))) *
        ((a.1 : Rat) / (a.2 : Rat) + (b.1 : Rat) / (b.2 : Rat) + (c.1 : Rat) / (c.2 : Rat)) := by grind
  rw [hassoc, Rat.inv_mul_cancel _ hprod_ne] at hfin
  grind

/-- **THEOREM (Exact Polynomial Zero-Sum Soundness):**
    If `checkPolySumZero p s1 s2 = true`, then for EVERY basis evaluation `B : Nat → Rat`,
    `evalPolyPairs B 0 p + evalPolyPairs B 0 s1 + evalPolyPairs B 0 s2 = 0`. -/
theorem checkPolySumZero_sound (B : Nat → Rat) :
    ∀ (k : Nat) (p s1 s2 : List (Int × Int)),
      checkPolySumZero p s1 s2 = true →
      evalPolyPairs B k p + evalPolyPairs B k s1 + evalPolyPairs B k s2 = 0 := by
  intro k p
  induction p generalizing k with
  | nil =>
    intro s1 s2 h
    cases s1 <;> cases s2 <;> simp [checkPolySumZero, evalPolyPairs] at h ⊢ <;> grind
  | cons a as ih =>
    intro s1 s2 h
    cases s1 with
    | nil => simp [checkPolySumZero] at h
    | cons b bs =>
      cases s2 with
      | nil => simp [checkPolySumZero] at h
      | cons c cs =>
        simp only [checkPolySumZero, Bool.and_eq_true] at h
        have h0 := checkPairTripleZero_sound a b c h.1
        have hrest := ih (k + 1) bs cs h.2
        simp only [evalPolyPairs]
        have hfac : pairToRat a * B k + pairToRat b * B k + pairToRat c * B k =
            (pairToRat a + pairToRat b + pairToRat c) * B k := by grind
        grind

end Translative3DV1
