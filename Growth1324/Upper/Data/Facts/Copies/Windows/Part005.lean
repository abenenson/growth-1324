import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part001
import Growth1324.Upper.Data.Copies.WindowFiles.Part002

/-! Copy tests of blocks 15360 to 17791 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece015360 : runs file03 part03 15360 4 = true := by decide +kernel
theorem piece015616 : runs file03 part03 15616 5 = true := by decide +kernel
theorem piece015936 : runs file03 part03 15936 3 = true := by decide +kernel
theorem piece016128 : runs file03 part03 16128 3 = true := by decide +kernel
theorem piece016320 : runs file03 part03 16320 1 = true := by decide +kernel
theorem piece016384 : runs file04 part04 16384 3 = true := by decide +kernel
theorem piece016576 : runs file04 part04 16576 4 = true := by decide +kernel
theorem piece016832 : runs file04 part04 16832 3 = true := by decide +kernel
theorem piece017024 : runs file04 part04 17024 3 = true := by decide +kernel
theorem piece017216 : runs file04 part04 17216 2 = true := by decide +kernel
theorem piece017344 : runs file04 part04 17344 3 = true := by decide +kernel
theorem piece017536 : runs file04 part04 17536 2 = true := by decide +kernel
theorem piece017664 : runs file04 part04 17664 1 = true := by decide +kernel
theorem piece017728 : runs file04 part04 17728 1 = true := by decide +kernel

end SharedChecks
