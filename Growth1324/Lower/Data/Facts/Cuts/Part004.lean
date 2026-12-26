module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 39 to 51 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut039_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 414 26688 = true := by decide +kernel
theorem cut040_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 406 27102 = true := by decide +kernel
theorem cut041_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 356 27508 = true := by decide +kernel
theorem cut042_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 348 27864 = true := by decide +kernel
theorem cut043_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 373 28212 = true := by decide +kernel
theorem cut044_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 339 28585 = true := by decide +kernel
theorem cut045_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 341 28924 = true := by decide +kernel
theorem cut046_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 361 29265 = true := by decide +kernel
theorem cut047_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 336 29626 = true := by decide +kernel
theorem cut048_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 335 29962 = true := by decide +kernel
theorem cut049_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 318 30297 = true := by decide +kernel
theorem cut050_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 369 30615 = true := by decide +kernel
theorem cut051_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 445 30984 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
