module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 91 to 103 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut091_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 303 45244 = true := by decide +kernel
theorem cut092_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 362 45547 = true := by decide +kernel
theorem cut093_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 292 45909 = true := by decide +kernel
theorem cut094_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 371 46201 = true := by decide +kernel
theorem cut095_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 403 46572 = true := by decide +kernel
theorem cut096_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 378 46975 = true := by decide +kernel
theorem cut097_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 297 47353 = true := by decide +kernel
theorem cut098_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 281 47650 = true := by decide +kernel
theorem cut099_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 274 47931 = true := by decide +kernel
theorem cut100_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 259 48205 = true := by decide +kernel
theorem cut101_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 251 48464 = true := by decide +kernel
theorem cut102_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 254 48715 = true := by decide +kernel
theorem cut103_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 251 48969 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
