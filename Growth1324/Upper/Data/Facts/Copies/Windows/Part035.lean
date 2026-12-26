import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part015

/-! Copy tests of blocks 259072 to 269695 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece259072 : runs file63 part63 259072 16 = true := by decide +kernel
theorem piece260096 : runs file63 part63 260096 16 = true := by decide +kernel
theorem piece261120 : runs file63 part63 261120 16 = true := by decide +kernel
theorem piece262144 : runs file64 part64 262144 16 = true := by decide +kernel
theorem piece263168 : runs file64 part64 263168 16 = true := by decide +kernel
theorem piece264192 : runs file64 part64 264192 16 = true := by decide +kernel
theorem piece265216 : runs file64 part64 265216 16 = true := by decide +kernel
theorem piece266240 : runs file65 part65 266240 16 = true := by decide +kernel
theorem piece267264 : runs file65 part65 267264 6 = true := by decide +kernel
theorem piece267648 : runs file65 part65 267648 16 = true := by decide +kernel
theorem piece268672 : runs file65 part65 268672 16 = true := by decide +kernel

end SharedChecks
