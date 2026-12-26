import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part009

/-! Copy tests of blocks 158464 to 165887 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece158464 : runs file38 part38 158464 3 = true := by decide +kernel
theorem piece158656 : runs file38 part38 158656 6 = true := by decide +kernel
theorem piece159040 : runs file38 part38 159040 11 = true := by decide +kernel
theorem piece159744 : runs file39 part39 159744 16 = true := by decide +kernel
theorem piece160768 : runs file39 part39 160768 16 = true := by decide +kernel
theorem piece161792 : runs file39 part39 161792 16 = true := by decide +kernel
theorem piece162816 : runs file39 part39 162816 15 = true := by decide +kernel
theorem piece163776 : runs file39 part39 163776 1 = true := by decide +kernel
theorem piece163840 : runs file40 part40 163840 16 = true := by decide +kernel
theorem piece164864 : runs file40 part40 164864 16 = true := by decide +kernel

end SharedChecks
