import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part008
import Growth1324.Upper.Data.Copies.WindowFiles.Part009

/-! Copy tests of blocks 134912 to 146431 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece134912 : runs file32 part32 134912 4 = true := by decide +kernel
theorem piece135168 : runs file33 part33 135168 16 = true := by decide +kernel
theorem piece136192 : runs file33 part33 136192 16 = true := by decide +kernel
theorem piece137216 : runs file33 part33 137216 16 = true := by decide +kernel
theorem piece138240 : runs file33 part33 138240 16 = true := by decide +kernel
theorem piece139264 : runs file34 part34 139264 16 = true := by decide +kernel
theorem piece140288 : runs file34 part34 140288 16 = true := by decide +kernel
theorem piece141312 : runs file34 part34 141312 16 = true := by decide +kernel
theorem piece142336 : runs file34 part34 142336 16 = true := by decide +kernel
theorem piece143360 : runs file35 part35 143360 16 = true := by decide +kernel
theorem piece144384 : runs file35 part35 144384 16 = true := by decide +kernel
theorem piece145408 : runs file35 part35 145408 16 = true := by decide +kernel

end SharedChecks
