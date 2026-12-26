import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part006

/-! Copy tests of blocks 106112 to 110591 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece106112 : runs file25 part25 106112 2 = true := by decide +kernel
theorem piece106240 : runs file25 part25 106240 4 = true := by decide +kernel
theorem piece106496 : runs file26 part26 106496 2 = true := by decide +kernel
theorem piece106624 : runs file26 part26 106624 5 = true := by decide +kernel
theorem piece106944 : runs file26 part26 106944 13 = true := by decide +kernel
theorem piece107776 : runs file26 part26 107776 14 = true := by decide +kernel
theorem piece108672 : runs file26 part26 108672 3 = true := by decide +kernel
theorem piece108864 : runs file26 part26 108864 12 = true := by decide +kernel
theorem piece109632 : runs file26 part26 109632 11 = true := by decide +kernel
theorem piece110336 : runs file26 part26 110336 4 = true := by decide +kernel

end SharedChecks
