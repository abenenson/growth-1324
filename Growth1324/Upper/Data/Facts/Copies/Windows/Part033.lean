import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part014

/-! Copy tests of blocks 236288 to 246783 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece236288 : runs file57 part57 236288 16 = true := by decide +kernel
theorem piece237312 : runs file57 part57 237312 4 = true := by decide +kernel
theorem piece237568 : runs file58 part58 237568 16 = true := by decide +kernel
theorem piece238592 : runs file58 part58 238592 16 = true := by decide +kernel
theorem piece239616 : runs file58 part58 239616 16 = true := by decide +kernel
theorem piece240640 : runs file58 part58 240640 16 = true := by decide +kernel
theorem piece241664 : runs file59 part59 241664 16 = true := by decide +kernel
theorem piece242688 : runs file59 part59 242688 16 = true := by decide +kernel
theorem piece243712 : runs file59 part59 243712 16 = true := by decide +kernel
theorem piece244736 : runs file59 part59 244736 16 = true := by decide +kernel
theorem piece245760 : runs file60 part60 245760 16 = true := by decide +kernel

end SharedChecks
