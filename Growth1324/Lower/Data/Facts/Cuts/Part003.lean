module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.CutTest
public import Growth1324.Lower.Data.Bills.Pages.Table

/-! Cuts of rows: pages 26 to 38 of 155, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem cut026_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 557 18715 = true := by decide +kernel
theorem cut027_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 726 19272 = true := by decide +kernel
theorem cut028_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 618 19998 = true := by decide +kernel
theorem cut029_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 719 20616 = true := by decide +kernel
theorem cut030_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 424 21335 = true := by decide +kernel
theorem cut031_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 557 21759 = true := by decide +kernel
theorem cut032_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 716 22316 = true := by decide +kernel
theorem cut033_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 696 23032 = true := by decide +kernel
theorem cut034_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 699 23728 = true := by decide +kernel
theorem cut035_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 885 24427 = true := by decide +kernel
theorem cut036_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 516 25312 = true := by decide +kernel
theorem cut037_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 453 25828 = true := by decide +kernel
theorem cut038_ok : rowsFit boxes BillTest.Store.cell BillTest.Store.rows 407 26281 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
