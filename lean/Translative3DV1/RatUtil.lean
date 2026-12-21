import Init

/-!
# Exact Rational Arithmetic Helpers (`Translative3DV1.RatUtil`)

Pure-`Init` (zero Mathlib) exact rational arithmetic lemmas and finite-sum
helpers used across the `Translative3DV1` formalization.
-/

namespace Translative3DV1

/-- Sum of `f k` for `k = 0, 1, ..., n - 1`. -/
def sumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

theorem sumRange_zero (f : Nat → Rat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Rat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_add (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_sub (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun k => f k - g k) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_congr {n : Nat} {f g : Nat → Rat}
    (h : ∀ k, k < n → f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange_succ, ih]; grind

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange_zero]
    symm
    exact sumRange_zero_fn n
  | succ m ih =>
    simp only [sumRange_succ, ih]
    rw [← sumRange_add]

theorem sumRange_nonneg (n : Nat) (f : Nat → Rat)
    (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    grind

theorem sumRange_le (n : Nat) (f g : Nat → Rat)
    (h : ∀ k, k < n → f k ≤ g k) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    grind

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hge : 0 ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := by
    intro h
    have h1 : a * b * b⁻¹ = 0 := by rw [h]; grind
    have h2 : a * (b * b⁻¹) = 0 := by grind
    rw [Rat.mul_inv_cancel b (by grind)] at h2
    grind
  grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h1 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    rwa [h2] at h1

theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact rat_mul_pos h h
  · have hpos : 0 < -x := by grind
    have h1 : 0 < (-x) * (-x) := rat_mul_pos hpos hpos
    have h2 : (-x) * (-x) = x * x := by grind
    rwa [h2] at h1

theorem rat_inv_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  by_cases h : 0 < b⁻¹
  · exact h
  · have hle : 0 ≤ -b⁻¹ := by grind
    have hmul : 0 ≤ b * (-b⁻¹) := Rat.mul_nonneg (by grind) hle
    have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact rat_mul_pos ha (rat_inv_pos hb)

theorem rat_le_of_mul_pos_le {c x y : Rat} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  have hdiff : 0 ≤ c * (y - x) := by grind
  have hmul : 0 ≤ c⁻¹ * (c * (y - x)) := Rat.mul_nonneg (by have := rat_inv_pos hc; grind) hdiff
  have h1 : c⁻¹ * (c * (y - x)) = (c⁻¹ * c) * (y - x) := by grind
  rw [h1, Rat.inv_mul_cancel c (by grind)] at hmul
  grind

theorem rat_lt_of_mul_pos_lt {c x y : Rat} (hc : 0 < c) (h : c * x < c * y) : x < y := by
  have hdiff : 0 < c * (y - x) := by grind
  have hmul : 0 < c⁻¹ * (c * (y - x)) := rat_mul_pos (rat_inv_pos hc) hdiff
  have h1 : c⁻¹ * (c * (y - x)) = (c⁻¹ * c) * (y - x) := by grind
  rw [h1, Rat.inv_mul_cancel c (by grind)] at hmul
  grind

theorem rat_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : (0 : Rat) ≤ (k : Rat) := by
      induction k with
      | zero => simp
      | succ m ih =>
        have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
        grind
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

theorem rat_intCast_pos {z : Int} (hz : 0 < z) : (0 : Rat) < (z : Rat) := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (absurd hz (by decide))
    | succ k' =>
      have h : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_ofNat_pos (Nat.succ_pos k')
      have heq : ((Int.ofNat (k' + 1) : Int) : Rat) = ((k' + 1 : Nat) : Rat) := rfl
      rw [heq]; exact h
  | negSucc _ => omega

theorem rat_abs_eq_natAbs (z : Int) :
    ((Int.ofNat z.natAbs : Int) : Rat) = if 0 ≤ z then (z : Rat) else -(z : Rat) := by
  cases z with
  | ofNat k => simp
  | negSucc k =>
    have h1 : ¬ ((0 : Int) ≤ Int.negSucc k) := by omega
    have h2 : (Int.ofNat (Int.negSucc k).natAbs : Int) = -(Int.negSucc k) := by
      simp [Int.natAbs]
    simp only [h1, ↓reduceIte, h2]
    grind

theorem rat_abs_quad_bound (e x y : Rat) :
    -(if 0 ≤ e then e else -e) * (x * x + y * y) ≤ 2 * e * x * y := by
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]
    have hsq : 0 ≤ (x + y) * (x + y) := rat_sq_nonneg (x + y)
    have hm : 0 ≤ e * ((x + y) * (x + y)) := Rat.mul_nonneg he hsq
    grind
  · simp only [he, ↓reduceIte]
    have hne : 0 ≤ -e := by grind
    have hsq : 0 ≤ (x - y) * (x - y) := rat_sq_nonneg (x - y)
    have hm : 0 ≤ (-e) * ((x - y) * (x - y)) := Rat.mul_nonneg hne hsq
    grind

/-- Exact rational absolute value. -/
def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs
  by_cases hx : 0 ≤ x <;> simp [hx] <;> grind

theorem ratAbs_div_pos {a b : Rat} (hb : 0 < b) :
    ratAbs (a / b) = ratAbs a / b := by
  unfold ratAbs
  by_cases ha : 0 ≤ a
  · have hdiv : 0 ≤ a / b := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg ha (by have := rat_inv_pos hb; grind)
    simp [ha, hdiv]
  · have hdiv : ¬ (0 ≤ a / b) := by
      intro hle
      have hmul : 0 ≤ (a / b) * b := Rat.mul_nonneg hle (by grind)
      rw [Rat.div_def] at hmul
      have hre : a * b⁻¹ * b = a * (b⁻¹ * b) := by grind
      rw [hre, Rat.inv_mul_cancel b (by grind)] at hmul
      grind
    simp only [ha, hdiv, ↓reduceIte]
    rw [Rat.div_def, Rat.div_def]
    grind

theorem ratAbs_intCast (z : Int) : ((Int.ofNat z.natAbs : Int) : Rat) = ratAbs (z : Rat) := by
  rw [rat_abs_eq_natAbs]
  unfold ratAbs
  by_cases h1 : (0 : Int) ≤ z
  · have h2 : (0 : Rat) ≤ (z : Rat) := by
      by_cases hz0 : z = 0
      · subst hz0; decide
      · have hp := rat_intCast_pos (show 0 < z by omega); grind
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ((0 : Rat) ≤ (z : Rat)) := by
      have hp := rat_intCast_pos (show 0 < -z by omega)
      have hn : ((-z : Int) : Rat) = -(z : Rat) := by grind
      rw [hn] at hp; grind
    simp only [h1, h2, ↓reduceIte]

theorem rat_sum_pos {m : Nat} {f : Nat → Rat}
    (hf : ∀ i, i < m → 0 ≤ f i) (hex : ∃ i, i < m ∧ 0 < f i) :
    0 < sumRange m f := by
  induction m with
  | zero => rcases hex with ⟨_, hi, _⟩; omega
  | succ m' ih =>
    rcases hex with ⟨i0, hi0, hpos0⟩
    rw [sumRange_succ]
    by_cases heq : i0 = m'
    · rw [heq] at hpos0
      have h1 : 0 ≤ sumRange m' f := sumRange_nonneg m' f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      grind
    · have h1 : 0 < sumRange m' f := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) ⟨i0, by omega, hpos0⟩
      have h2 : 0 ≤ f m' := hf m' (Nat.lt_succ_self m')
      grind

end Translative3DV1
