module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! The unit is positive because it is a power of a positive number. No digit is read. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem unit_pos : 0 < D := by
  unfold D
  exact Nat.pow_pos (Nat.succ_pos 9)

end Domino.Shard
