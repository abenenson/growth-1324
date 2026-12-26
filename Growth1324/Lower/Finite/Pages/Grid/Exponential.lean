module

public import Growth1324.Lower.Finite.Pages.Grid.Steps.SquareLink
public import Growth1324.Lower.Finite.Pages.Grid.Steps.HornerLink
public import Growth1324.Lower.Finite.Pages.Grid.Steps.TwoProducts

/-! The exponential of the reader in use is the one of `Domino.Checker`. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

theorem expUp_eq (z : Int) : expUp z = Checker.expGrid z := by
  simp only [expUp, Checker.expGrid, Checker.horner, Checker.square, horner_eq, squares_eq,
    ceil_eq, unit_eq, base_eq, Nat.two_mul]

end Domino.Shard
