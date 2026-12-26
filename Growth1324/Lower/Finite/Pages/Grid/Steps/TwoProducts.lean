module

public import Growth1324.Lower.Finite.Pages.Grid.Unit

/-! Two products with the unit, evaluated once. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem base_eq : 64 * Checker.scale = 640000000000000000 := by
  simp only [Checker.scale, Nat.reduceMul]

theorem range_eq : 32 * D = 320000000000000000 := by
  rw [unit_eq]
  simp only [Checker.scale, Nat.reduceMul]

end Domino.Shard
