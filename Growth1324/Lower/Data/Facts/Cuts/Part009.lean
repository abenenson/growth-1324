module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 104 to 116 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut104_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 246 49220 = true := by decide +kernel
theorem cut105_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 226 49466 = true := by decide +kernel
theorem cut106_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 230 49692 = true := by decide +kernel
theorem cut107_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 223 49922 = true := by decide +kernel
theorem cut108_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 229 50145 = true := by decide +kernel
theorem cut109_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 224 50374 = true := by decide +kernel
theorem cut110_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 224 50598 = true := by decide +kernel
theorem cut111_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 225 50822 = true := by decide +kernel
theorem cut112_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 225 51047 = true := by decide +kernel
theorem cut113_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 220 51272 = true := by decide +kernel
theorem cut114_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 237 51492 = true := by decide +kernel
theorem cut115_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 252 51729 = true := by decide +kernel
theorem cut116_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 223 51981 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
