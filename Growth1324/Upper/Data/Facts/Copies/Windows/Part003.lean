import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part000
import Growth1324.Upper.Data.Copies.WindowFiles.Part001

/-! Copy tests of blocks 3904 to 8191 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece003904 : runs file00 part00 3904 1 = true := by decide +kernel
theorem piece003968 : runs file00 part00 3968 1 = true := by decide +kernel
theorem piece004032 : runs file00 part00 4032 1 = true := by decide +kernel
theorem piece004096 : runs file01 part01 4096 1 = true := by decide +kernel
theorem piece004160 : runs file01 part01 4160 1 = true := by decide +kernel
theorem piece004224 : runs file01 part01 4224 1 = true := by decide +kernel
theorem piece004288 : runs file01 part01 4288 16 = true := by decide +kernel
theorem piece005312 : runs file01 part01 5312 16 = true := by decide +kernel
theorem piece006336 : runs file01 part01 6336 16 = true := by decide +kernel
theorem piece007360 : runs file01 part01 7360 13 = true := by decide +kernel

end SharedChecks
