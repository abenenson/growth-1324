module

public import Growth1324.Lower.Analytic.Endpoint.SimpleSite

/-! # Rational isolation of the small red root -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

/-- A size range containing the full crossing tile. -/
def turnSizes : Set ℝ :=
  Icc (17707916032808755427971961 / 10^26) (17707916032808755427971962 / 10^26)

/-- An inner interval of the proposed red marker enclosure. -/
def redRange : Set ℝ :=
  Ioo (1949353744696070216258157 / 10^25) (1949353744696070216258161 / 10^25)

/-- Work with the cubic in the size variable instead of enclosing a radical. -/
theorem red_signs {t : ℝ} (ht : t ∈ turnSizes) :
    redDiv t (1949353744696070216258157 / 10^25) < 0 ∧
    0 < redDiv t (1949353744696070216258161 / 10^25) := by
  obtain ⟨a,b⟩ := ht
  have lo : (0:ℝ) ≤ 17707916032808755427971961 / 10^26 := by norm_num
  have a2 := pow_le_pow_left₀ lo a 2
  have a3 := pow_le_pow_left₀ lo a 3
  have b2 := pow_le_pow_left₀ (lo.trans a) b 2
  have b3 := pow_le_pow_left₀ (lo.trans a) b 3
  unfold redDiv
  constructor
  · apply Left.neg_of_mul_neg_right _ (by norm_num :
      (0:ℝ) ≤ 1949353744696070216258157 / 10^25)
    rw [denominator _ _ _ (by norm_num)]
    norm_num [U,L,m,ell,y,c,d,chosen]
    linarith only [a,a2,a3,b,b2,b3]
  apply pos_of_mul_pos_right _ (by norm_num :
    (0:ℝ) ≤ 1949353744696070216258161 / 10^25)
  rw [denominator _ _ _ (by norm_num)]
  norm_num [U,L,m,ell,y,c,d,chosen]
  linarith only [a,a2,a3,b,b2,b3]

/-- The actual simple red zero lies in the stated interval for every size in the tile. -/
theorem red_bracket {t : ℝ} (ht : t ∈ turnSizes) :
    p t ∈ redRange ∧ redDiv t (p t) = 0 ∧ deriv (redDiv t) (p t) ≠ 0 := by
  have lo : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hi : t ≤ 1/5 := ht.2.trans (by norm_num)
  have hv := (v_bounds lo.le hi).1
  obtain ⟨a,b⟩ := red_signs ht
  refine ⟨⟨?_,?_⟩,sub_eq_zero.mpr (small_zero lo hi),redDiv_simple lo hi⟩
  · by_contra! e
    have k' := k_bound lo.le hi
      (show (1949353744696070216258157:ℝ) / 10^25 ≤ 1 by norm_num)
    have m := mul_nonneg (sub_nonneg.mpr e) k'.le
    rw [← factor lo.le hi (by norm_num)] at m
    exact m.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) a) hv)
  by_contra! e
  have k' := k_bound lo.le hi
    (show (1949353744696070216258161:ℝ) / 10^25 ≤ 1 by norm_num)
  have m := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) k'.le
  rw [← factor lo.le hi (by norm_num)] at m
  exact m.not_gt (mul_pos (mul_pos (by norm_num) b) hv)

end
end Domino.Motif.Eight
