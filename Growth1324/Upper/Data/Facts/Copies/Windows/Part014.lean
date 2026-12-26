import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part004
import Growth1324.Upper.Data.Copies.WindowFiles.Part005

/-! Copy tests of blocks 85888 to 92927 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece085888 : runs file20 part20 85888 2 = true := by decide +kernel
theorem piece086016 : runs file21 part21 86016 9 = true := by decide +kernel
theorem piece086592 : runs file21 part21 86592 16 = true := by decide +kernel
theorem piece087616 : runs file21 part21 87616 16 = true := by decide +kernel
theorem piece088640 : runs file21 part21 88640 16 = true := by decide +kernel
theorem piece089664 : runs file21 part21 89664 7 = true := by decide +kernel
theorem piece090112 : runs file22 part22 90112 11 = true := by decide +kernel
theorem piece090816 : runs file22 part22 90816 14 = true := by decide +kernel
theorem piece091712 : runs file22 part22 91712 2 = true := by decide +kernel
theorem piece091840 : runs file22 part22 91840 5 = true := by decide +kernel
theorem piece092160 : runs file22 part22 92160 12 = true := by decide +kernel

end SharedChecks
