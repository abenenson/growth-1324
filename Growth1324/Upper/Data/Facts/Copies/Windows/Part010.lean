import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part003

/-! Copy tests of blocks 70656 to 76031 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece070656 : runs file17 part17 70656 16 = true := by decide +kernel
theorem piece071680 : runs file17 part17 71680 16 = true := by decide +kernel
theorem piece072704 : runs file17 part17 72704 16 = true := by decide +kernel
theorem piece073728 : runs file18 part18 73728 16 = true := by decide +kernel
theorem piece074752 : runs file18 part18 74752 8 = true := by decide +kernel
theorem piece075264 : runs file18 part18 75264 1 = true := by decide +kernel
theorem piece075328 : runs file18 part18 75328 1 = true := by decide +kernel
theorem piece075392 : runs file18 part18 75392 1 = true := by decide +kernel
theorem piece075456 : runs file18 part18 75456 1 = true := by decide +kernel
theorem piece075520 : runs file18 part18 75520 2 = true := by decide +kernel
theorem piece075648 : runs file18 part18 75648 4 = true := by decide +kernel
theorem piece075904 : runs file18 part18 75904 1 = true := by decide +kernel
theorem piece075968 : runs file18 part18 75968 1 = true := by decide +kernel

end SharedChecks
