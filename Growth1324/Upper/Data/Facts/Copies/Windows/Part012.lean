import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part004

/-! Copy tests of blocks 78464 to 81535 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece078464 : runs file19 part19 78464 12 = true := by decide +kernel
theorem piece079232 : runs file19 part19 79232 15 = true := by decide +kernel
theorem piece080192 : runs file19 part19 80192 1 = true := by decide +kernel
theorem piece080256 : runs file19 part19 80256 1 = true := by decide +kernel
theorem piece080320 : runs file19 part19 80320 1 = true := by decide +kernel
theorem piece080384 : runs file19 part19 80384 1 = true := by decide +kernel
theorem piece080448 : runs file19 part19 80448 1 = true := by decide +kernel
theorem piece080512 : runs file19 part19 80512 4 = true := by decide +kernel
theorem piece080768 : runs file19 part19 80768 2 = true := by decide +kernel
theorem piece080896 : runs file19 part19 80896 2 = true := by decide +kernel
theorem piece081024 : runs file19 part19 81024 4 = true := by decide +kernel
theorem piece081280 : runs file19 part19 81280 2 = true := by decide +kernel
theorem piece081408 : runs file19 part19 81408 2 = true := by decide +kernel

end SharedChecks
