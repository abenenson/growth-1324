import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part009
import Growth1324.Upper.Data.Copies.WindowFiles.Part010

/-! Copy tests of blocks 165888 to 176127 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece165888 : runs file40 part40 165888 16 = true := by decide +kernel
theorem piece166912 : runs file40 part40 166912 16 = true := by decide +kernel
theorem piece167936 : runs file41 part41 167936 16 = true := by decide +kernel
theorem piece168960 : runs file41 part41 168960 16 = true := by decide +kernel
theorem piece169984 : runs file41 part41 169984 16 = true := by decide +kernel
theorem piece171008 : runs file41 part41 171008 16 = true := by decide +kernel
theorem piece172032 : runs file42 part42 172032 16 = true := by decide +kernel
theorem piece173056 : runs file42 part42 173056 16 = true := by decide +kernel
theorem piece174080 : runs file42 part42 174080 16 = true := by decide +kernel
theorem piece175104 : runs file42 part42 175104 16 = true := by decide +kernel

end SharedChecks
