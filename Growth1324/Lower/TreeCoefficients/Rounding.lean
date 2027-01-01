module

public import Growth1324.Lower.TreeCoefficients.Branch
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! Executable scalar tests. Numerators and denominators are rational so the
same checks apply before and after clearing a common denominator. -/

namespace Growth1324.Lower.TreeCoefficients

variable {n d v : ℚ} {s k : ℕ}

/-- Allow any nonnegative downward approximation. -/
def divCheck (n d v : ℚ) : Bool :=
  decide (0 < d ∧ 0 ≤ v ∧ v * d ≤ n)

theorem divCheck_iff :
    divCheck n d v = true ↔ 0 < (d : ℝ) ∧ 0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ) / d := by
  rw [divCheck, decide_eq_true_eq]
  have h : (0 < d ∧ 0 ≤ v ∧ v * d ≤ n) ↔
      0 < (d : ℝ) ∧ 0 ≤ (v : ℝ) ∧ (v : ℝ) * d ≤ (n : ℝ) := by norm_cast
  rw [h]
  exact and_congr_right fun hd => and_congr_right fun _ => (le_div_iff₀ hd).symm

/-- Require the exact floor at scale `s`, using two cross products. -/
def scaleCheck (n d : ℚ) (s k : ℕ) : Bool :=
  decide (0 < s ∧ 0 < d ∧ (k : ℚ) * d ≤ n * s ∧ n * s < ((k : ℚ) + 1) * d)

theorem scaleCheck_iff :
    scaleCheck n d s k = true ↔
      0 < s ∧ 0 < d ∧ 0 ≤ n ∧ ⌊n * s / d⌋₊ = k := by
  rw [scaleCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨hs, hd, hl, hu⟩
    have hn : 0 ≤ n := nonneg_of_mul_nonneg_left
      (le_trans (by positivity : 0 ≤ (k : ℚ) * d) hl) (by exact_mod_cast hs)
    refine ⟨hs, hd, hn, (Nat.floor_eq_iff (by positivity : 0 ≤ n * s / d)).mpr ?_⟩
    exact ⟨(le_div_iff₀ hd).mpr hl, (div_lt_iff₀ hd).mpr hu⟩
  · rintro ⟨hs, hd, hn, h⟩
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (by positivity : 0 ≤ n * s / d)).mp h
    exact ⟨hs, hd, (le_div_iff₀ hd).mp hl, (div_lt_iff₀ hd).mp hu⟩

theorem scaleCheck_divCheck (h : scaleCheck n d s k = true) :
    divCheck n d ((k : ℚ) / s) = true := by
  rw [scaleCheck, decide_eq_true_eq] at h
  obtain ⟨hs, hd, hl, _⟩ := h
  rw [divCheck, decide_eq_true_eq]
  exact ⟨hd, by positivity, (le_div_iff₀ hd).mp
    ((div_le_div_iff₀ (by exact_mod_cast hs : 0 < (s : ℚ)) hd).mpr hl)⟩

theorem scaleCheck_sound (h : scaleCheck n d s k = true) :
    0 < s ∧ 0 < (d : ℝ) ∧ 0 ≤ (k : ℝ) / s ∧ (k : ℝ) / s ≤ (n : ℝ) / d := by
  refine ⟨(scaleCheck_iff.mp h).1, ?_⟩
  simpa using divCheck_iff.mp (scaleCheck_divCheck h)

end Growth1324.Lower.TreeCoefficients
