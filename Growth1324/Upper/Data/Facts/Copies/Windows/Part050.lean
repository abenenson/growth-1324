import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part022

/-! Copy tests of blocks 380160 to 392191 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece380160 : runs file92 part92 380160 11 = true := by decide +kernel
theorem piece380864 : runs file92 part92 380864 1 = true := by decide +kernel
theorem piece380928 : runs file93 part93 380928 16 = true := by decide +kernel
theorem piece381952 : runs file93 part93 381952 16 = true := by decide +kernel
theorem piece382976 : runs file93 part93 382976 16 = true := by decide +kernel
theorem piece384000 : runs file93 part93 384000 16 = true := by decide +kernel
theorem piece385024 : runs file94 part94 385024 16 = true := by decide +kernel
theorem piece386048 : runs file94 part94 386048 16 = true := by decide +kernel
theorem piece387072 : runs file94 part94 387072 16 = true := by decide +kernel
theorem piece388096 : runs file94 part94 388096 16 = true := by decide +kernel
theorem piece389120 : runs file95 part95 389120 16 = true := by decide +kernel
theorem piece390144 : runs file95 part95 390144 16 = true := by decide +kernel
theorem piece391168 : runs file95 part95 391168 16 = true := by decide +kernel

end SharedChecks
