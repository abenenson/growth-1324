import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part009

/-! Copy tests of blocks 146432 to 158463 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece146432 : runs file35 part35 146432 16 = true := by decide +kernel
theorem piece147456 : runs file36 part36 147456 16 = true := by decide +kernel
theorem piece148480 : runs file36 part36 148480 16 = true := by decide +kernel
theorem piece149504 : runs file36 part36 149504 16 = true := by decide +kernel
theorem piece150528 : runs file36 part36 150528 16 = true := by decide +kernel
theorem piece151552 : runs file37 part37 151552 16 = true := by decide +kernel
theorem piece152576 : runs file37 part37 152576 16 = true := by decide +kernel
theorem piece153600 : runs file37 part37 153600 16 = true := by decide +kernel
theorem piece154624 : runs file37 part37 154624 16 = true := by decide +kernel
theorem piece155648 : runs file38 part38 155648 16 = true := by decide +kernel
theorem piece156672 : runs file38 part38 156672 16 = true := by decide +kernel
theorem piece157696 : runs file38 part38 157696 12 = true := by decide +kernel

end SharedChecks
