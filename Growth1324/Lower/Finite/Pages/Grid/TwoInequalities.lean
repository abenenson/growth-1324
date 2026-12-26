module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! The present test as two inequalities. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem old_iff {r q s : Nat} {z : Int} :
    oldTest r q s z = true ↔ z.natAbs ≤ 32*D ∧ r * expUp z + q ≤ s := by
  simp only [oldTest, Bool.and_eq_true, Nat.ble_eq]

end Domino.Shard
