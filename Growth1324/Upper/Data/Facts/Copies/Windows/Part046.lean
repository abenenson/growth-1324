import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part020
import Growth1324.Upper.Data.Copies.WindowFiles.Part021

/-! Copy tests of blocks 348160 to 352959 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece348160 : runs file85 part85 348160 16 = true := by decide +kernel
theorem piece349184 : runs file85 part85 349184 16 = true := by decide +kernel
theorem piece350208 : runs file85 part85 350208 8 = true := by decide +kernel
theorem piece350720 : runs file85 part85 350720 4 = true := by decide +kernel
theorem piece350976 : runs file85 part85 350976 3 = true := by decide +kernel
theorem piece351168 : runs file85 part85 351168 4 = true := by decide +kernel
theorem piece351424 : runs file85 part85 351424 5 = true := by decide +kernel
theorem piece351744 : runs file85 part85 351744 4 = true := by decide +kernel
theorem piece352000 : runs file85 part85 352000 4 = true := by decide +kernel
theorem piece352256 : runs file86 part86 352256 5 = true := by decide +kernel
theorem piece352576 : runs file86 part86 352576 6 = true := by decide +kernel

end SharedChecks
