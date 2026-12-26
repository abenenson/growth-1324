import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part000

/-! Copy tests of blocks 2560 to 3903 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece002560 : runs file00 part00 2560 6 = true := by decide +kernel
theorem piece002944 : runs file00 part00 2944 5 = true := by decide +kernel
theorem piece003264 : runs file00 part00 3264 1 = true := by decide +kernel
theorem piece003328 : runs file00 part00 3328 1 = true := by decide +kernel
theorem piece003392 : runs file00 part00 3392 1 = true := by decide +kernel
theorem piece003456 : runs file00 part00 3456 1 = true := by decide +kernel
theorem piece003520 : runs file00 part00 3520 1 = true := by decide +kernel
theorem piece003584 : runs file00 part00 3584 1 = true := by decide +kernel
theorem piece003648 : runs file00 part00 3648 1 = true := by decide +kernel
theorem piece003712 : runs file00 part00 3712 1 = true := by decide +kernel
theorem piece003776 : runs file00 part00 3776 1 = true := by decide +kernel
theorem piece003840 : runs file00 part00 3840 1 = true := by decide +kernel

end SharedChecks
