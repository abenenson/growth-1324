import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part012

/-! Copy tests of blocks 192512 to 200319 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece192512 : runs file47 part47 192512 16 = true := by decide +kernel
theorem piece193536 : runs file47 part47 193536 15 = true := by decide +kernel
theorem piece194496 : runs file47 part47 194496 7 = true := by decide +kernel
theorem piece194944 : runs file47 part47 194944 16 = true := by decide +kernel
theorem piece195968 : runs file47 part47 195968 10 = true := by decide +kernel
theorem piece196608 : runs file48 part48 196608 16 = true := by decide +kernel
theorem piece197632 : runs file48 part48 197632 16 = true := by decide +kernel
theorem piece198656 : runs file48 part48 198656 14 = true := by decide +kernel
theorem piece199552 : runs file48 part48 199552 12 = true := by decide +kernel

end SharedChecks
