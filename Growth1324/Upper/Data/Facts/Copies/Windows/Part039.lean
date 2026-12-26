import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part017

/-! Copy tests of blocks 289600 to 296895 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece289600 : runs file70 part70 289600 15 = true := by decide +kernel
theorem piece290560 : runs file70 part70 290560 4 = true := by decide +kernel
theorem piece290816 : runs file71 part71 290816 16 = true := by decide +kernel
theorem piece291840 : runs file71 part71 291840 16 = true := by decide +kernel
theorem piece292864 : runs file71 part71 292864 16 = true := by decide +kernel
theorem piece293888 : runs file71 part71 293888 14 = true := by decide +kernel
theorem piece294784 : runs file71 part71 294784 2 = true := by decide +kernel
theorem piece294912 : runs file72 part72 294912 15 = true := by decide +kernel
theorem piece295872 : runs file72 part72 295872 16 = true := by decide +kernel

end SharedChecks
