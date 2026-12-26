module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 13 to 25 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut013_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 1015 10874 = true := by decide +kernel
theorem cut014_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 969 11889 = true := by decide +kernel
theorem cut015_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 804 12858 = true := by decide +kernel
theorem cut016_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 574 13662 = true := by decide +kernel
theorem cut017_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 529 14236 = true := by decide +kernel
theorem cut018_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 448 14765 = true := by decide +kernel
theorem cut019_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 497 15213 = true := by decide +kernel
theorem cut020_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 474 15710 = true := by decide +kernel
theorem cut021_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 446 16184 = true := by decide +kernel
theorem cut022_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 442 16630 = true := by decide +kernel
theorem cut023_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 363 17072 = true := by decide +kernel
theorem cut024_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 624 17435 = true := by decide +kernel
theorem cut025_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 656 18059 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
