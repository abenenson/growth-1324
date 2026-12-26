module

public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.AllAddresses
public import Growth1324.Lower.Finite.Prices.Chart.Store.IndexHints

/-! # Hints of the rows whose code is a column

Column `j` names the row with its code, `axis j`. `cols_all` has the bound of that row and the equality of the two
codes. The test here adds that the index table finds the row by the code.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart

/-- A reader of codes finds the row that column `j` names. -/
def axisTest (find : Checker.Direct.Code → Nat) (g : Grid) (j : Nat) : Bool :=
  Nat.beq (find (g.col j).key) (g.axis j)

theorem axis_run : every 2498 (fun j ↦ atNat j (axisTest rowHint table)) = true := by decide +kernel

/-- **Every column finds its row by its code.** -/
theorem axis_hints : ∀ j < 2498,
    shared.axis j < 3321 ∧ (shared.row (shared.axis j)).key = (shared.col j).key ∧
      rowHint (shared.col j).key = shared.axis j := by
  intro j hj
  have ok := cols_all j (Nat.zero_le _) hj
  simp only [Grid.colOk,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at ok
  have run := Grid.every_iff.mp axis_run j hj
  rw [atNat_eq] at run
  exact ⟨ok.1.1.2,ok.1.2,Nat.eq_of_beq_eq_true run⟩

end Domino.Motif.TreeChart
