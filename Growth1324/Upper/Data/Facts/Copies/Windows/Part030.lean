import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part012
import Growth1324.Upper.Data.Copies.WindowFiles.Part013

/-! Copy tests of blocks 210944 to 218111 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece210944 : runs file51 part51 210944 16 = true := by decide +kernel
theorem piece211968 : runs file51 part51 211968 2 = true := by decide +kernel
theorem piece212096 : runs file51 part51 212096 6 = true := by decide +kernel
theorem piece212480 : runs file51 part51 212480 8 = true := by decide +kernel
theorem piece212992 : runs file52 part52 212992 16 = true := by decide +kernel
theorem piece214016 : runs file52 part52 214016 16 = true := by decide +kernel
theorem piece215040 : runs file52 part52 215040 16 = true := by decide +kernel
theorem piece216064 : runs file52 part52 216064 16 = true := by decide +kernel
theorem piece217088 : runs file53 part53 217088 16 = true := by decide +kernel

end SharedChecks
