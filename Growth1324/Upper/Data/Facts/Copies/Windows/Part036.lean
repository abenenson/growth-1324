import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part015

/-! Copy tests of blocks 269696 to 278527 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece269696 : runs file65 part65 269696 10 = true := by decide +kernel
theorem piece270336 : runs file66 part66 270336 16 = true := by decide +kernel
theorem piece271360 : runs file66 part66 271360 16 = true := by decide +kernel
theorem piece272384 : runs file66 part66 272384 16 = true := by decide +kernel
theorem piece273408 : runs file66 part66 273408 16 = true := by decide +kernel
theorem piece274432 : runs file67 part67 274432 16 = true := by decide +kernel
theorem piece275456 : runs file67 part67 275456 16 = true := by decide +kernel
theorem piece276480 : runs file67 part67 276480 16 = true := by decide +kernel
theorem piece277504 : runs file67 part67 277504 16 = true := by decide +kernel

end SharedChecks
