import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part000

/-! Copy tests of blocks 832 to 2559 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece000832 : runs file00 part00 832 1 = true := by decide +kernel
theorem piece000896 : runs file00 part00 896 1 = true := by decide +kernel
theorem piece000960 : runs file00 part00 960 1 = true := by decide +kernel
theorem piece001024 : runs file00 part00 1024 1 = true := by decide +kernel
theorem piece001088 : runs file00 part00 1088 1 = true := by decide +kernel
theorem piece001152 : runs file00 part00 1152 1 = true := by decide +kernel
theorem piece001216 : runs file00 part00 1216 7 = true := by decide +kernel
theorem piece001664 : runs file00 part00 1664 4 = true := by decide +kernel
theorem piece001920 : runs file00 part00 1920 1 = true := by decide +kernel
theorem piece001984 : runs file00 part00 1984 1 = true := by decide +kernel
theorem piece002048 : runs file00 part00 2048 1 = true := by decide +kernel
theorem piece002112 : runs file00 part00 2112 4 = true := by decide +kernel
theorem piece002368 : runs file00 part00 2368 3 = true := by decide +kernel

end SharedChecks
