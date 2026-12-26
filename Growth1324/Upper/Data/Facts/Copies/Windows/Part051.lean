import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part022

/-! Copy tests of blocks 392192 to 392347 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece392192 : runs file95 part95 392192 2 = true := by decide +kernel
theorem piece392320 : run file95 part95 392320 28 = true := by decide +kernel

end SharedChecks
