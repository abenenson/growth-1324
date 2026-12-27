import Tests.Paper.RootCount

/-! # The region where the series 𝓕(s,t) converges

Section 5.3, the first paragraph. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

/-- The terms of 𝓕(s,t) with T = ∅ converge absolutely for |s| ≤ 1 and 0 ≤ t ≤ 1/5. -/
theorem empty_series_converges {s t : ℝ} (hs : |s| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (fun U ↦ |t^nodes U * ω .nil U * mₛ s U|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun U ↦ ?_)
    (Eight.pure_forest (abs_nonneg s) hs ht ht')
  have weight : 0 ≤ t^nodes U * Eight.mass U := mul_nonneg (pow_nonneg ht _) (Eight.mass_pos U).le
  rw [RootCount.ω_nil,σ_eq,mₛ_eq,abs_mul,abs_of_nonneg weight,Eight.oneSide]
  exact mul_le_mul_of_nonneg_left (Eight.abs_marker s U) weight

/-- The whole series 𝓕(s,t), the sum of tⁿ ω(T,U) m_s(U) over all pairs (T,U) with n = |T| + |U|, converges absolutely
for |s| ≤ 1 and |t| ≤ 1/10. -/
theorem series_converges {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1/10) :
    Summable (fun p ↦ |pairTerm t (fun _ ↦ 1) (mₛ s) p|) := by
  have h : Summable (pairTerm t (fun _ ↦ 1) (mₛ s)) := by
    rw [summable_pairs,storedTerm_marker]
    exact Eight.origin_sum hs ht
  exact h.abs

/-- info: 'PaperLower.empty_series_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_series_converges
/-- info: 'PaperLower.series_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms series_converges

end
end PaperLower
