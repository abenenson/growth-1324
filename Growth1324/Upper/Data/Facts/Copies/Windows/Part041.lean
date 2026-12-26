import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part018

/-! Copy tests of blocks 304128 to 312319 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece304128 : runs file74 part74 304128 16 = true := by decide +kernel
theorem piece305152 : runs file74 part74 305152 16 = true := by decide +kernel
theorem piece306176 : runs file74 part74 306176 16 = true := by decide +kernel
theorem piece307200 : runs file75 part75 307200 16 = true := by decide +kernel
theorem piece308224 : runs file75 part75 308224 16 = true := by decide +kernel
theorem piece309248 : runs file75 part75 309248 13 = true := by decide +kernel
theorem piece310080 : runs file75 part75 310080 16 = true := by decide +kernel
theorem piece311104 : runs file75 part75 311104 3 = true := by decide +kernel
theorem piece311296 : runs file76 part76 311296 16 = true := by decide +kernel

end SharedChecks
