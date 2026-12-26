module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 52 to 64 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut052_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 374 31429 = true := by decide +kernel
theorem cut053_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 438 31803 = true := by decide +kernel
theorem cut054_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 406 32241 = true := by decide +kernel
theorem cut055_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 459 32647 = true := by decide +kernel
theorem cut056_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 520 33106 = true := by decide +kernel
theorem cut057_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 347 33626 = true := by decide +kernel
theorem cut058_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 313 33973 = true := by decide +kernel
theorem cut059_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 429 34286 = true := by decide +kernel
theorem cut060_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 446 34715 = true := by decide +kernel
theorem cut061_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 529 35161 = true := by decide +kernel
theorem cut062_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 369 35690 = true := by decide +kernel
theorem cut063_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 560 36059 = true := by decide +kernel
theorem cut064_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 534 36619 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
