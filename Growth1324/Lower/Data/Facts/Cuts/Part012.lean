module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 143 to 153 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut143_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 181 57749 = true := by decide +kernel
theorem cut144_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 175 57930 = true := by decide +kernel
theorem cut145_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 167 58105 = true := by decide +kernel
theorem cut146_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 167 58272 = true := by decide +kernel
theorem cut147_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 167 58439 = true := by decide +kernel
theorem cut148_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 163 58606 = true := by decide +kernel
theorem cut149_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 170 58769 = true := by decide +kernel
theorem cut150_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 163 58939 = true := by decide +kernel
theorem cut151_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 159 59102 = true := by decide +kernel
theorem cut152_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 152 59261 = true := by decide +kernel
theorem cut153_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 150 59413 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
