module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 154 to 154 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut154_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 86 59563 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
