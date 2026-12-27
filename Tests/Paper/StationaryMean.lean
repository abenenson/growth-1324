import Growth1324.Lower.Finite.Matching.RandomDelay
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The mean of a mark in the window

Section 4.6 and Appendix C, (37). -/

namespace PaperLower
open Domino.Reverse
noncomputable section

/-- (37), (eq:stationarymean): at every position k₀+i of the window, 0 ≤ i < k, the mean of 𝔣 differs from the
stationary mean by at most max|𝔣| m Var 𝒩 / w², where w = m^{2/3} and k₀ + k + w ≤ m 𝔼𝒩. This bound is max|𝔣| Var 𝒩 ·
m^{-1/3}, which is O(m^{-1/3}).

`Words α` is the law of one unit. An outcome `a` has the probability `w.p a` and consists of `w.len a` marks, at most
k₀ = `w.cap`. `w.mean` and `w.variance` are the mean and the variance of their number 𝒩, `f a j` is the value of 𝔣 at
the mark number j, and M is a bound for |𝔣|. `w.stationary f` is the mean of ∑ 𝔣 over one unit, divided by 𝔼𝒩.
`w.padded f m t` is the mean of 𝔣 at the position t after m independent units, with i blanks in front with the
probability ℙ(𝒩 > i)/𝔼𝒩. It counts 0 if there is no mark at this position. -/
theorem eq_stationarymean {α : Type} [Fintype α] (w : Words α) (f : α → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a j, j < w.len a → |f a j| ≤ M) {m k i : ℕ} (hm : 0 < m)
    (window : w.cap + k + (m:ℝ)^(2/3:ℝ) ≤ m * w.mean) (hi : i < k) :
    |w.padded f m (w.cap + i) - w.stationary f| ≤ M * (m * w.variance / ((m:ℝ)^(2/3:ℝ))^2) ∧
      M * (m * w.variance / ((m:ℝ)^(2/3:ℝ))^2) = M * w.variance * (m:ℝ)^(-(1/3):ℝ) := by
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  constructor
  · refine w.padded_error hM hf m (w.cap+i) (by omega) _ (Real.rpow_pos_of_pos pos _) ?_
    have le : (i:ℝ) ≤ k := Nat.cast_le.mpr hi.le
    push_cast
    linarith only [window,le]
  · have square : ((m:ℝ)^(2/3:ℝ))^2 = (m:ℝ)^(4/3:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul pos.le]
      norm_num
    have power : (m:ℝ)^(-(1/3):ℝ) = m / ((m:ℝ)^(2/3:ℝ))^2 := by
      rw [square,show (-(1/3):ℝ) = 1 - 4/3 by norm_num,Real.rpow_sub pos,Real.rpow_one]
    rw [power]
    ring

/-- info: 'PaperLower.eq_stationarymean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_stationarymean

end
end PaperLower
