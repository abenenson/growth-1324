import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part021

/-! Copy tests of blocks 352960 to 363519 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece352960 : runs file86 part86 352960 5 = true := by decide +kernel
theorem piece353280 : runs file86 part86 353280 5 = true := by decide +kernel
theorem piece353600 : runs file86 part86 353600 16 = true := by decide +kernel
theorem piece354624 : runs file86 part86 354624 16 = true := by decide +kernel
theorem piece355648 : runs file86 part86 355648 11 = true := by decide +kernel
theorem piece356352 : runs file87 part87 356352 16 = true := by decide +kernel
theorem piece357376 : runs file87 part87 357376 16 = true := by decide +kernel
theorem piece358400 : runs file87 part87 358400 16 = true := by decide +kernel
theorem piece359424 : runs file87 part87 359424 16 = true := by decide +kernel
theorem piece360448 : runs file88 part88 360448 16 = true := by decide +kernel
theorem piece361472 : runs file88 part88 361472 16 = true := by decide +kernel
theorem piece362496 : runs file88 part88 362496 16 = true := by decide +kernel

end SharedChecks
