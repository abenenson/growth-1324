import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part005

/-! Copy tests of blocks 92928 to 102399 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece092928 : runs file22 part22 92928 16 = true := by decide +kernel
theorem piece093952 : runs file22 part22 93952 4 = true := by decide +kernel
theorem piece094208 : runs file23 part23 94208 16 = true := by decide +kernel
theorem piece095232 : runs file23 part23 95232 16 = true := by decide +kernel
theorem piece096256 : runs file23 part23 96256 16 = true := by decide +kernel
theorem piece097280 : runs file23 part23 97280 16 = true := by decide +kernel
theorem piece098304 : runs file24 part24 98304 7 = true := by decide +kernel
theorem piece098752 : runs file24 part24 98752 16 = true := by decide +kernel
theorem piece099776 : runs file24 part24 99776 16 = true := by decide +kernel
theorem piece100800 : runs file24 part24 100800 16 = true := by decide +kernel
theorem piece101824 : runs file24 part24 101824 9 = true := by decide +kernel

end SharedChecks
