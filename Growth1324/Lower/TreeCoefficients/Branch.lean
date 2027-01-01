module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The degree-zero equation and its branch test. -/

namespace Growth1324.Lower.TreeCoefficients

variable {p y : ℝ}

/-- The smaller root at vertex weight `p ^ 2`. -/
noncomputable def smallRoot (p : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * p ^ 2)) / (2 * p ^ 2)

theorem twiceWeight_pos (hp : 1 / 4 ≤ p) : 0 < 2 * p ^ 2 := by
  have : 0 < p := by linarith
  positivity

theorem discriminant_pos (hp : 1 / 4 ≤ p) (hq : p < 1 / 2) :
    0 < 1 - 4 * p ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 / 2 + p by linarith)]

theorem smallRoot_gap (hp : 1 / 4 ≤ p) :
    1 - 2 * p ^ 2 * smallRoot p = Real.sqrt (1 - 4 * p ^ 2) := by
  have h : smallRoot p * (2 * p ^ 2) = 1 - Real.sqrt (1 - 4 * p ^ 2) :=
    (eq_div_iff (twiceWeight_pos hp).ne').mp rfl
  linarith

theorem smallRoot_denoms (hp : 1 / 4 ≤ p) (hq : p < 1 / 2) :
    0 < 1 - 2 * p ^ 2 * smallRoot p ∧ 0 < 1 - p ^ 2 * smallRoot p := by
  have h := Real.sqrt_pos.mpr (discriminant_pos hp hq)
  rw [← smallRoot_gap hp] at h
  exact ⟨h, by linarith⟩

theorem smallRoot_eq (hp : 1 / 4 ≤ p) (hq : p < 1 / 2) :
    smallRoot p = 1 + p ^ 2 * smallRoot p ^ 2 := by
  have h := Real.sq_sqrt (discriminant_pos hp hq).le
  rw [← smallRoot_gap hp] at h
  apply mul_left_cancel₀ (show 4 * p ^ 2 ≠ 0 by linarith [twiceWeight_pos hp])
  linear_combination -h

theorem smallRoot_pos (hp : 1 / 4 ≤ p) (hq : p < 1 / 2) : 0 < smallRoot p := by
  rw [smallRoot_eq hp hq]
  positivity

theorem root_abs (hy : y = 1 + p ^ 2 * y ^ 2) :
    Real.sqrt (1 - 4 * p ^ 2) = |1 - 2 * p ^ 2 * y| := by
  have h : 1 - 4 * p ^ 2 = (1 - 2 * p ^ 2 * y) ^ 2 := by
    linear_combination 4 * p ^ 2 * hy
  rw [h, Real.sqrt_sq_eq_abs]

theorem smallRoot_le (hp : 1 / 4 ≤ p) (hy : y = 1 + p ^ 2 * y ^ 2) :
    smallRoot p ≤ y := by
  apply (div_le_iff₀ (twiceWeight_pos hp)).mpr
  rw [root_abs hy]
  linarith [le_abs_self (1 - 2 * p ^ 2 * y)]

/-- A series satisfying the quadratic still needs the nonnegative gap. -/
theorem eq_smallRoot_iff (hp : 1 / 4 ≤ p) (hy : y = 1 + p ^ 2 * y ^ 2) :
    y = smallRoot p ↔ 0 ≤ 1 - 2 * p ^ 2 * y := by
  constructor
  · rintro rfl
    rw [smallRoot_gap hp]
    exact Real.sqrt_nonneg _
  · intro h
    apply (eq_div_iff (twiceWeight_pos hp).ne').mpr
    rw [root_abs hy, abs_of_nonneg h]
    ring

/-- In particular, a bound by two on the summed series suffices. -/
theorem eq_smallRoot_of_le_two (hp : 1 / 4 ≤ p) (hq : p < 1 / 2)
    (hy : y = 1 + p ^ 2 * y ^ 2) (hb : y ≤ 2) : y = smallRoot p := by
  apply (eq_smallRoot_iff hp hy).mpr
  linarith [discriminant_pos hp hq, mul_le_mul_of_nonneg_left hb (twiceWeight_pos hp).le]

theorem le_smallRoot_iff (hp : 1 / 4 ≤ p) :
    y ≤ smallRoot p ↔
      0 ≤ 1 - 2 * p ^ 2 * y ∧ 1 - 4 * p ^ 2 ≤ (1 - 2 * p ^ 2 * y) ^ 2 := by
  rw [smallRoot, le_div_iff₀ (twiceWeight_pos hp), ← Real.sqrt_le_iff]
  constructor <;> intro h <;> linarith

/-- Both the sign and the square comparison are rational checks. -/
def rootCheck (r c : ℚ) : Bool :=
  decide (0 ≤ c ∧ 0 ≤ 1 - 2 * r ^ 2 * c ∧ 1 - 4 * r ^ 2 ≤ (1 - 2 * r ^ 2 * c) ^ 2)

theorem rootCheck_iff {r c : ℚ} (hp : 1 / 4 ≤ (r : ℝ)) :
    rootCheck r c = true ↔ 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ smallRoot r := by
  rw [rootCheck, decide_eq_true_eq, le_smallRoot_iff hp]
  norm_cast

end Growth1324.Lower.TreeCoefficients
