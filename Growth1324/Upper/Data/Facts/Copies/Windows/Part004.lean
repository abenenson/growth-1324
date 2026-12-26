import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part001

/-! Copy tests of blocks 8192 to 15359 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece008192 : runs file02 part02 8192 16 = true := by decide +kernel
theorem piece009216 : runs file02 part02 9216 16 = true := by decide +kernel
theorem piece010240 : runs file02 part02 10240 16 = true := by decide +kernel
theorem piece011264 : runs file02 part02 11264 16 = true := by decide +kernel
theorem piece012288 : runs file03 part03 12288 16 = true := by decide +kernel
theorem piece013312 : runs file03 part03 13312 16 = true := by decide +kernel
theorem piece014336 : runs file03 part03 14336 6 = true := by decide +kernel
theorem piece014720 : runs file03 part03 14720 4 = true := by decide +kernel
theorem piece014976 : runs file03 part03 14976 6 = true := by decide +kernel

end SharedChecks
