import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part007
import Growth1324.Upper.Data.Copies.WindowFiles.Part008

/-! Copy tests of blocks 119744 to 126975 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece119744 : runs file29 part29 119744 1 = true := by decide +kernel
theorem piece119808 : runs file29 part29 119808 1 = true := by decide +kernel
theorem piece119872 : runs file29 part29 119872 3 = true := by decide +kernel
theorem piece120064 : runs file29 part29 120064 4 = true := by decide +kernel
theorem piece120320 : runs file29 part29 120320 11 = true := by decide +kernel
theorem piece121024 : runs file29 part29 121024 11 = true := by decide +kernel
theorem piece121728 : runs file29 part29 121728 5 = true := by decide +kernel
theorem piece122048 : runs file29 part29 122048 13 = true := by decide +kernel
theorem piece122880 : runs file30 part30 122880 16 = true := by decide +kernel
theorem piece123904 : runs file30 part30 123904 16 = true := by decide +kernel
theorem piece124928 : runs file30 part30 124928 16 = true := by decide +kernel
theorem piece125952 : runs file30 part30 125952 16 = true := by decide +kernel

end SharedChecks
