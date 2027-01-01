module

public import Growth1324.GrowthRate

@[expose] public section

/-! Terms that must be refused. Each item must produce one error containing `mismatch`. -/

open Filter Topology
namespace Growth1324

abbrev Any (P : ℝ → Prop) : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → P L

-- G1 | mismatch | no premises
example : GrowthRate1324 := growth_rate_1324_of_bounds

-- G2 | mismatch | the lower bound alone
example (lower : Any (11 < ·)) : GrowthRate1324 := growth_rate_1324_of_bounds lower

-- G3 | mismatch | the upper bound in the place of the lower one
example (upper : Any (· < 12)) : GrowthRate1324 := by
  with_reducible exact growth_rate_1324_of_bounds upper upper

-- G4 | mismatch | an upper bound that is not strict
example (lower : Any (11 < ·)) (upper : Any (· ≤ 12)) : GrowthRate1324 := by
  with_reducible exact growth_rate_1324_of_bounds lower upper

-- G5 | mismatch | a lower bound that is not strict
example (lower : Any (11 ≤ ·)) (upper : Any (· < 12)) : GrowthRate1324 := by
  with_reducible exact growth_rate_1324_of_bounds lower upper

-- S1 | mismatch | the weaker theorem in the place of the main theorem
example : StrongGrowthRate1324 := growth_rate_1324

-- S2 | mismatch | the main theorem from the lower bound alone
example : StrongGrowthRate1324 := strong_growth_rate_1324_of_bounds forest_lower_bound

-- S3 | mismatch | a larger number than the one that is proved
example : (11.36 : ℝ) < Forest.Strip.L := by
  with_reducible exact forest_lower_bound

end Growth1324
