import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part019
import Growth1324.Upper.Data.Copies.WindowFiles.Part020

/-! Copy tests of blocks 330752 to 338751 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece330752 : runs file80 part80 330752 16 = true := by decide +kernel
theorem piece331776 : runs file81 part81 331776 16 = true := by decide +kernel
theorem piece332800 : runs file81 part81 332800 16 = true := by decide +kernel
theorem piece333824 : runs file81 part81 333824 16 = true := by decide +kernel
theorem piece334848 : runs file81 part81 334848 16 = true := by decide +kernel
theorem piece335872 : runs file82 part82 335872 16 = true := by decide +kernel
theorem piece336896 : runs file82 part82 336896 16 = true := by decide +kernel
theorem piece337920 : runs file82 part82 337920 13 = true := by decide +kernel

end SharedChecks
