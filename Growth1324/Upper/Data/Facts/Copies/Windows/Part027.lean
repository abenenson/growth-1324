import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part011

/-! Copy tests of blocks 186816 to 192511 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece186816 : runs file45 part45 186816 5 = true := by decide +kernel
theorem piece187136 : runs file45 part45 187136 6 = true := by decide +kernel
theorem piece187520 : runs file45 part45 187520 14 = true := by decide +kernel
theorem piece188416 : runs file46 part46 188416 6 = true := by decide +kernel
theorem piece188800 : runs file46 part46 188800 4 = true := by decide +kernel
theorem piece189056 : runs file46 part46 189056 12 = true := by decide +kernel
theorem piece189824 : runs file46 part46 189824 7 = true := by decide +kernel
theorem piece190272 : runs file46 part46 190272 16 = true := by decide +kernel
theorem piece191296 : runs file46 part46 191296 16 = true := by decide +kernel
theorem piece192320 : runs file46 part46 192320 3 = true := by decide +kernel

end SharedChecks
