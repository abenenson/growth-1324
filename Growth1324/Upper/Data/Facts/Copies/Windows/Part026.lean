import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part010
import Growth1324.Upper.Data.Copies.WindowFiles.Part011

/-! Copy tests of blocks 179520 to 186815 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece179520 : runs file43 part43 179520 11 = true := by decide +kernel
theorem piece180224 : runs file44 part44 180224 10 = true := by decide +kernel
theorem piece180864 : runs file44 part44 180864 6 = true := by decide +kernel
theorem piece181248 : runs file44 part44 181248 15 = true := by decide +kernel
theorem piece182208 : runs file44 part44 182208 13 = true := by decide +kernel
theorem piece183040 : runs file44 part44 183040 16 = true := by decide +kernel
theorem piece184064 : runs file44 part44 184064 4 = true := by decide +kernel
theorem piece184320 : runs file45 part45 184320 16 = true := by decide +kernel
theorem piece185344 : runs file45 part45 185344 16 = true := by decide +kernel
theorem piece186368 : runs file45 part45 186368 7 = true := by decide +kernel

end SharedChecks
