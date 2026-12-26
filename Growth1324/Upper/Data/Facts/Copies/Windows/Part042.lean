import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part018
import Growth1324.Upper.Data.Copies.WindowFiles.Part019

/-! Copy tests of blocks 312320 to 321535 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece312320 : runs file76 part76 312320 16 = true := by decide +kernel
theorem piece313344 : runs file76 part76 313344 10 = true := by decide +kernel
theorem piece313984 : runs file76 part76 313984 6 = true := by decide +kernel
theorem piece314368 : runs file76 part76 314368 16 = true := by decide +kernel
theorem piece315392 : runs file77 part77 315392 16 = true := by decide +kernel
theorem piece316416 : runs file77 part77 316416 16 = true := by decide +kernel
theorem piece317440 : runs file77 part77 317440 16 = true := by decide +kernel
theorem piece318464 : runs file77 part77 318464 16 = true := by decide +kernel
theorem piece319488 : runs file78 part78 319488 16 = true := by decide +kernel
theorem piece320512 : runs file78 part78 320512 16 = true := by decide +kernel

end SharedChecks
