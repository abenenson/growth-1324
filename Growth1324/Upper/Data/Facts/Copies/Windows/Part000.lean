import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part000

/-! Copy tests of blocks 0 to 831 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece000000 : runs file00 part00 0 1 = true := by decide +kernel
theorem piece000064 : runs file00 part00 64 1 = true := by decide +kernel
theorem piece000128 : runs file00 part00 128 1 = true := by decide +kernel
theorem piece000192 : runs file00 part00 192 1 = true := by decide +kernel
theorem piece000256 : runs file00 part00 256 1 = true := by decide +kernel
theorem piece000320 : runs file00 part00 320 1 = true := by decide +kernel
theorem piece000384 : runs file00 part00 384 2 = true := by decide +kernel
theorem piece000512 : runs file00 part00 512 2 = true := by decide +kernel
theorem piece000640 : runs file00 part00 640 1 = true := by decide +kernel
theorem piece000704 : runs file00 part00 704 1 = true := by decide +kernel
theorem piece000768 : runs file00 part00 768 1 = true := by decide +kernel

end SharedChecks
