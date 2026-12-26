module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 0 to 12 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut000_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 999 0 = true := by decide +kernel
theorem cut001_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 842 999 = true := by decide +kernel
theorem cut002_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 943 1841 = true := by decide +kernel
theorem cut003_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 1057 2784 = true := by decide +kernel
theorem cut004_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 1000 3841 = true := by decide +kernel
theorem cut005_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 614 4841 = true := by decide +kernel
theorem cut006_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 698 5455 = true := by decide +kernel
theorem cut007_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 489 6153 = true := by decide +kernel
theorem cut008_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 785 6642 = true := by decide +kernel
theorem cut009_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 933 7427 = true := by decide +kernel
theorem cut010_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 927 8360 = true := by decide +kernel
theorem cut011_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 911 9287 = true := by decide +kernel
theorem cut012_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 676 10198 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
