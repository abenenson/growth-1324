import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part008

/-! Copy tests of blocks 126976 to 134911 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece126976 : runs file31 part31 126976 11 = true := by decide +kernel
theorem piece127680 : runs file31 part31 127680 5 = true := by decide +kernel
theorem piece128000 : runs file31 part31 128000 11 = true := by decide +kernel
theorem piece128704 : runs file31 part31 128704 11 = true := by decide +kernel
theorem piece129408 : runs file31 part31 129408 16 = true := by decide +kernel
theorem piece130432 : runs file31 part31 130432 10 = true := by decide +kernel
theorem piece131072 : runs file32 part32 131072 16 = true := by decide +kernel
theorem piece132096 : runs file32 part32 132096 16 = true := by decide +kernel
theorem piece133120 : runs file32 part32 133120 16 = true := by decide +kernel
theorem piece134144 : runs file32 part32 134144 12 = true := by decide +kernel

end SharedChecks
