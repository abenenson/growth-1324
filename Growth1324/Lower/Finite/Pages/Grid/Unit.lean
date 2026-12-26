module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard
public import Growth1324.Lower.JoiningCell.Integers.ScoreTest

/-! The unit of the reader in use, as the literal of `Domino.Checker`. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem unit_eq : D = Checker.scale := by
  simp only [D, Checker.scale, Nat.reducePow]

end Domino.Shard
