import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part021
import Growth1324.Upper.Data.Copies.WindowFiles.Part022

/-! Copy tests of blocks 374656 to 380159 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece374656 : runs file91 part91 374656 8 = true := by decide +kernel
theorem piece375168 : runs file91 part91 375168 8 = true := by decide +kernel
theorem piece375680 : runs file91 part91 375680 11 = true := by decide +kernel
theorem piece376384 : runs file91 part91 376384 7 = true := by decide +kernel
theorem piece376832 : runs file92 part92 376832 9 = true := by decide +kernel
theorem piece377408 : runs file92 part92 377408 10 = true := by decide +kernel
theorem piece378048 : runs file92 part92 378048 16 = true := by decide +kernel
theorem piece379072 : runs file92 part92 379072 8 = true := by decide +kernel
theorem piece379584 : runs file92 part92 379584 9 = true := by decide +kernel

end SharedChecks
