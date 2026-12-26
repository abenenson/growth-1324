import Growth1324.GrowthRate
import Tests.Support.Upper.BoundFromPacket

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

-- G8 | mismatch | an integer certificate that fails its test
example (s : GlobalCheck.Packet) (bad : GlobalCheck.accept s = false) : Any (· < 12) := by
  with_reducible exact limit_lt_of_packet s bad

end Growth1324
