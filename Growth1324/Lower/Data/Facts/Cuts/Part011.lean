module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 130 to 142 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut130_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 196 55219 = true := by decide +kernel
theorem cut131_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 195 55415 = true := by decide +kernel
theorem cut132_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 194 55610 = true := by decide +kernel
theorem cut133_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 196 55804 = true := by decide +kernel
theorem cut134_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 194 56000 = true := by decide +kernel
theorem cut135_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 191 56194 = true := by decide +kernel
theorem cut136_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 191 56385 = true := by decide +kernel
theorem cut137_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 196 56576 = true := by decide +kernel
theorem cut138_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 193 56772 = true := by decide +kernel
theorem cut139_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 215 56965 = true := by decide +kernel
theorem cut140_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 196 57180 = true := by decide +kernel
theorem cut141_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 192 57376 = true := by decide +kernel
theorem cut142_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 181 57568 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
