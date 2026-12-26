import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part016

/-! Copy tests of blocks 278528 to 282495 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece278528 : runs file68 part68 278528 2 = true := by decide +kernel
theorem piece278656 : runs file68 part68 278656 3 = true := by decide +kernel
theorem piece278848 : runs file68 part68 278848 2 = true := by decide +kernel
theorem piece278976 : runs file68 part68 278976 3 = true := by decide +kernel
theorem piece279168 : runs file68 part68 279168 3 = true := by decide +kernel
theorem piece279360 : runs file68 part68 279360 2 = true := by decide +kernel
theorem piece279488 : runs file68 part68 279488 3 = true := by decide +kernel
theorem piece279680 : runs file68 part68 279680 15 = true := by decide +kernel
theorem piece280640 : runs file68 part68 280640 14 = true := by decide +kernel
theorem piece281536 : runs file68 part68 281536 15 = true := by decide +kernel

end SharedChecks
