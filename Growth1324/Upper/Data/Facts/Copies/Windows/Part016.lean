import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part006

/-! Copy tests of blocks 102400 to 106111 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece102400 : runs file25 part25 102400 8 = true := by decide +kernel
theorem piece102912 : runs file25 part25 102912 1 = true := by decide +kernel
theorem piece102976 : runs file25 part25 102976 1 = true := by decide +kernel
theorem piece103040 : runs file25 part25 103040 2 = true := by decide +kernel
theorem piece103168 : runs file25 part25 103168 2 = true := by decide +kernel
theorem piece103296 : runs file25 part25 103296 4 = true := by decide +kernel
theorem piece103552 : runs file25 part25 103552 2 = true := by decide +kernel
theorem piece103680 : runs file25 part25 103680 4 = true := by decide +kernel
theorem piece103936 : runs file25 part25 103936 2 = true := by decide +kernel
theorem piece104064 : runs file25 part25 104064 5 = true := by decide +kernel
theorem piece104384 : runs file25 part25 104384 12 = true := by decide +kernel
theorem piece105152 : runs file25 part25 105152 15 = true := by decide +kernel

end SharedChecks
