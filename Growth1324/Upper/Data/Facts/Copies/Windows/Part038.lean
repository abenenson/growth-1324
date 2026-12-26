import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part016
import Growth1324.Upper.Data.Copies.WindowFiles.Part017

/-! Copy tests of blocks 282496 to 289599 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece282496 : runs file68 part68 282496 2 = true := by decide +kernel
theorem piece282624 : runs file69 part69 282624 16 = true := by decide +kernel
theorem piece283648 : runs file69 part69 283648 16 = true := by decide +kernel
theorem piece284672 : runs file69 part69 284672 13 = true := by decide +kernel
theorem piece285504 : runs file69 part69 285504 16 = true := by decide +kernel
theorem piece286528 : runs file69 part69 286528 3 = true := by decide +kernel
theorem piece286720 : runs file70 part70 286720 16 = true := by decide +kernel
theorem piece287744 : runs file70 part70 287744 16 = true := by decide +kernel
theorem piece288768 : runs file70 part70 288768 13 = true := by decide +kernel

end SharedChecks
