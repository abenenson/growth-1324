import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part004

/-! Copy tests of blocks 81536 to 85887 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece081536 : runs file19 part19 81536 6 = true := by decide +kernel
theorem piece081920 : runs file20 part20 81920 5 = true := by decide +kernel
theorem piece082240 : runs file20 part20 82240 12 = true := by decide +kernel
theorem piece083008 : runs file20 part20 83008 15 = true := by decide +kernel
theorem piece083968 : runs file20 part20 83968 1 = true := by decide +kernel
theorem piece084032 : runs file20 part20 84032 2 = true := by decide +kernel
theorem piece084160 : runs file20 part20 84160 2 = true := by decide +kernel
theorem piece084288 : runs file20 part20 84288 8 = true := by decide +kernel
theorem piece084800 : runs file20 part20 84800 4 = true := by decide +kernel
theorem piece085056 : runs file20 part20 85056 2 = true := by decide +kernel
theorem piece085184 : runs file20 part20 85184 1 = true := by decide +kernel
theorem piece085248 : runs file20 part20 85248 10 = true := by decide +kernel

end SharedChecks
