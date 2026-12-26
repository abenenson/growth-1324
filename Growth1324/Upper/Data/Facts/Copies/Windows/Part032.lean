import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part013
import Growth1324.Upper.Data.Copies.WindowFiles.Part014

/-! Copy tests of blocks 227328 to 236287 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece227328 : runs file55 part55 227328 16 = true := by decide +kernel
theorem piece228352 : runs file55 part55 228352 16 = true := by decide +kernel
theorem piece229376 : runs file56 part56 229376 16 = true := by decide +kernel
theorem piece230400 : runs file56 part56 230400 16 = true := by decide +kernel
theorem piece231424 : runs file56 part56 231424 7 = true := by decide +kernel
theorem piece231872 : runs file56 part56 231872 14 = true := by decide +kernel
theorem piece232768 : runs file56 part56 232768 11 = true := by decide +kernel
theorem piece233472 : runs file57 part57 233472 16 = true := by decide +kernel
theorem piece234496 : runs file57 part57 234496 16 = true := by decide +kernel
theorem piece235520 : runs file57 part57 235520 12 = true := by decide +kernel

end SharedChecks
