module

public import Growth1324.Forest.EdgeBound
public import Growth1324.Forest.ProjectedEntropy

@[expose] public section

/-! # Complete pairs approaching the growth rate -/

namespace Growth1324.Forest.StationaryLower
open Filter Topology Real RowLaw ProjectedEntropy

/-- Complete pairs approximate the logarithmic growth rate from below. -/
theorem finite_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ (t G : ℕ) (rows : Finset Trace.Bits) (outcomes : Finset (Trace.Bits × Trace.Bits))
      (mass : ↥rows → ↥outcomes → ℝ), 1 ≤ t ∧ ReflectedEdge.EdgeLaw t G rows outcomes mass ∧
        log Strip.L - ε ≤ Entropy.cond mass / t := by
  have he := half_pos hε
  obtain ⟨D, hd, hD⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (log 4)).eventually (gt_mem_nhds he))).exists
  have hl : Tendsto (fun t : ℕ ↦ 2 * (3 * (D : ℝ) - 1) * log (t + 1 : ℝ) / t)
      atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_zero] using
      length_limit.const_mul (2 * (3 * (D : ℝ) - 1))
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hl.eventually (gt_mem_nhds he))).exists
  obtain ⟨G, rows, outcomes, mass, _, law, lowerBound, _⟩ :=
    EdgeBound.exists_law_score hd ht
  refine ⟨t, G, rows, outcomes, mass, ht, law, le_trans ?_ lowerBound⟩
  change log 4 / D < ε / 2 at hD
  change 2 * (3 * (D : ℝ) - 1) * log (t + 1 : ℝ) / t < ε / 2 at ht'
  linarith only [hD, ht']

/-- An arbitrary lower approximation to the first score passes to its maximum. -/
theorem maximize {b : ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ P ∈ matching, b - ε ≤ score P 0) :
    ∃ P ∈ matching, b ≤ score P 0 := by
  obtain ⟨R, hR, _⟩ := approx 1 zero_lt_one
  obtain ⟨P, hP, hmax⟩ := attained 0 ⟨R, hR⟩
  refine ⟨P, hP, ?_⟩
  by_contra! h
  obtain ⟨S, hS, hs⟩ := approx _ (half_pos (sub_pos.mpr h))
  have hu : score S 0 ≤ score P 0 := hmax hS
  linarith only [h, hs, hu]

end Growth1324.Forest.StationaryLower
