import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part013

/-! Copy tests of blocks 218112 to 227327 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece218112 : runs file53 part53 218112 16 = true := by decide +kernel
theorem piece219136 : runs file53 part53 219136 16 = true := by decide +kernel
theorem piece220160 : runs file53 part53 220160 16 = true := by decide +kernel
theorem piece221184 : runs file54 part54 221184 16 = true := by decide +kernel
theorem piece222208 : runs file54 part54 222208 16 = true := by decide +kernel
theorem piece223232 : runs file54 part54 223232 16 = true := by decide +kernel
theorem piece224256 : runs file54 part54 224256 16 = true := by decide +kernel
theorem piece225280 : runs file55 part55 225280 16 = true := by decide +kernel
theorem piece226304 : runs file55 part55 226304 16 = true := by decide +kernel

end SharedChecks
