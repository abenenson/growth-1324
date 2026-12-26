import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part020

/-! Copy tests of blocks 338752 to 348159 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece338752 : runs file82 part82 338752 14 = true := by decide +kernel
theorem piece339648 : runs file82 part82 339648 5 = true := by decide +kernel
theorem piece339968 : runs file83 part83 339968 16 = true := by decide +kernel
theorem piece340992 : runs file83 part83 340992 16 = true := by decide +kernel
theorem piece342016 : runs file83 part83 342016 16 = true := by decide +kernel
theorem piece343040 : runs file83 part83 343040 16 = true := by decide +kernel
theorem piece344064 : runs file84 part84 344064 16 = true := by decide +kernel
theorem piece345088 : runs file84 part84 345088 16 = true := by decide +kernel
theorem piece346112 : runs file84 part84 346112 16 = true := by decide +kernel
theorem piece347136 : runs file84 part84 347136 16 = true := by decide +kernel

end SharedChecks
