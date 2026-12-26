module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 117 to 129 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut117_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 232 52204 = true := by decide +kernel
theorem cut118_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 253 52436 = true := by decide +kernel
theorem cut119_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 268 52689 = true := by decide +kernel
theorem cut120_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 287 52957 = true := by decide +kernel
theorem cut121_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 240 53244 = true := by decide +kernel
theorem cut122_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 238 53484 = true := by decide +kernel
theorem cut123_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 228 53722 = true := by decide +kernel
theorem cut124_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 217 53950 = true := by decide +kernel
theorem cut125_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 215 54167 = true := by decide +kernel
theorem cut126_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 215 54382 = true := by decide +kernel
theorem cut127_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 214 54597 = true := by decide +kernel
theorem cut128_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 210 54811 = true := by decide +kernel
theorem cut129_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 198 55021 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
