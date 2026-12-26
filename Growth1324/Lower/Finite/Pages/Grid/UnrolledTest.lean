module

public import Growth1324.Lower.Finite.Pages.Grid.Exponential
public import Growth1324.Lower.JoiningCell.Integers.UnrolledTest

/-! The present test with the unrolled exponential of `Growth1324.Lower.JoiningCell.Integers.UnrolledTest`. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

def fastTest : Test := fun r q s z ↦
  Nat.ble z.natAbs (32*D) && Nat.ble (r * Checker.fastGrid z + q) s

theorem fast_eq : fastTest = oldTest := by
  funext r q s z
  simp only [fastTest, oldTest, Checker.fastGrid_eq, expUp_eq]

end Domino.Shard
