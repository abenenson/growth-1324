module

public import Growth1324.Lower.Finite.Pages.Shards.StoredShard
public import Growth1324.Lower.JoiningCell.Integers.ScoreTest

/-! The two rounded quotients agree. Both arguments are variables. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem ceil_eq (x y : Nat) : ceilDiv x y = Checker.ceilDiv x y := by
  rw [ceilDiv, Checker.ceilDiv]

end Domino.Shard
