module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 65 to 77 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut065_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 600 37153 = true := by decide +kernel
theorem cut066_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 374 37753 = true := by decide +kernel
theorem cut067_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 364 38127 = true := by decide +kernel
theorem cut068_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 353 38491 = true := by decide +kernel
theorem cut069_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 315 38844 = true := by decide +kernel
theorem cut070_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 324 39159 = true := by decide +kernel
theorem cut071_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 310 39483 = true := by decide +kernel
theorem cut072_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 316 39793 = true := by decide +kernel
theorem cut073_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 305 40109 = true := by decide +kernel
theorem cut074_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 282 40414 = true := by decide +kernel
theorem cut075_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 279 40696 = true := by decide +kernel
theorem cut076_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 286 40975 = true := by decide +kernel
theorem cut077_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 276 41261 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
