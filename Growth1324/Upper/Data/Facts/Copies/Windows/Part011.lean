import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part003
import Growth1324.Upper.Data.Copies.WindowFiles.Part004

/-! Copy tests of blocks 76032 to 78463 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece076032 : runs file18 part18 76032 1 = true := by decide +kernel
theorem piece076096 : runs file18 part18 76096 1 = true := by decide +kernel
theorem piece076160 : runs file18 part18 76160 3 = true := by decide +kernel
theorem piece076352 : runs file18 part18 76352 3 = true := by decide +kernel
theorem piece076544 : runs file18 part18 76544 1 = true := by decide +kernel
theorem piece076608 : runs file18 part18 76608 1 = true := by decide +kernel
theorem piece076672 : runs file18 part18 76672 1 = true := by decide +kernel
theorem piece076736 : runs file18 part18 76736 2 = true := by decide +kernel
theorem piece076864 : runs file18 part18 76864 9 = true := by decide +kernel
theorem piece077440 : runs file18 part18 77440 1 = true := by decide +kernel
theorem piece077504 : runs file18 part18 77504 2 = true := by decide +kernel
theorem piece077632 : runs file18 part18 77632 2 = true := by decide +kernel
theorem piece077760 : runs file18 part18 77760 1 = true := by decide +kernel
theorem piece077824 : runs file19 part19 77824 10 = true := by decide +kernel

end SharedChecks
