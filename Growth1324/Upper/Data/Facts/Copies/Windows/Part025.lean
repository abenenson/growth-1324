import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part010

/-! Copy tests of blocks 176128 to 179519 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece176128 : runs file43 part43 176128 1 = true := by decide +kernel
theorem piece176192 : runs file43 part43 176192 1 = true := by decide +kernel
theorem piece176256 : runs file43 part43 176256 1 = true := by decide +kernel
theorem piece176320 : runs file43 part43 176320 2 = true := by decide +kernel
theorem piece176448 : runs file43 part43 176448 1 = true := by decide +kernel
theorem piece176512 : runs file43 part43 176512 5 = true := by decide +kernel
theorem piece176832 : runs file43 part43 176832 5 = true := by decide +kernel
theorem piece177152 : runs file43 part43 177152 5 = true := by decide +kernel
theorem piece177472 : runs file43 part43 177472 7 = true := by decide +kernel
theorem piece177920 : runs file43 part43 177920 15 = true := by decide +kernel
theorem piece178880 : runs file43 part43 178880 5 = true := by decide +kernel
theorem piece179200 : runs file43 part43 179200 5 = true := by decide +kernel

end SharedChecks
