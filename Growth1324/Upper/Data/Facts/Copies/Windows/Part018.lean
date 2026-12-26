import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part007

/-! Copy tests of blocks 110592 to 119743 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece110592 : runs file27 part27 110592 16 = true := by decide +kernel
theorem piece111616 : runs file27 part27 111616 16 = true := by decide +kernel
theorem piece112640 : runs file27 part27 112640 16 = true := by decide +kernel
theorem piece113664 : runs file27 part27 113664 16 = true := by decide +kernel
theorem piece114688 : runs file28 part28 114688 13 = true := by decide +kernel
theorem piece115520 : runs file28 part28 115520 16 = true := by decide +kernel
theorem piece116544 : runs file28 part28 116544 16 = true := by decide +kernel
theorem piece117568 : runs file28 part28 117568 16 = true := by decide +kernel
theorem piece118592 : runs file28 part28 118592 3 = true := by decide +kernel
theorem piece118784 : runs file29 part29 118784 15 = true := by decide +kernel

end SharedChecks
