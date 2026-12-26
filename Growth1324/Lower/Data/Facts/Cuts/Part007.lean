module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 78 to 90 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut078_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 270 41537 = true := by decide +kernel
theorem cut079_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 286 41807 = true := by decide +kernel
theorem cut080_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 273 42093 = true := by decide +kernel
theorem cut081_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 271 42366 = true := by decide +kernel
theorem cut082_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 278 42637 = true := by decide +kernel
theorem cut083_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 271 42915 = true := by decide +kernel
theorem cut084_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 261 43186 = true := by decide +kernel
theorem cut085_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 273 43447 = true := by decide +kernel
theorem cut086_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 304 43720 = true := by decide +kernel
theorem cut087_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 313 44024 = true := by decide +kernel
theorem cut088_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 350 44337 = true := by decide +kernel
theorem cut089_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 304 44687 = true := by decide +kernel
theorem cut090_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 253 44991 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
