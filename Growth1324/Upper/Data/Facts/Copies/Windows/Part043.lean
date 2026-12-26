import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part019

/-! Copy tests of blocks 321536 to 330751 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece321536 : runs file78 part78 321536 16 = true := by decide +kernel
theorem piece322560 : runs file78 part78 322560 16 = true := by decide +kernel
theorem piece323584 : runs file79 part79 323584 16 = true := by decide +kernel
theorem piece324608 : runs file79 part79 324608 16 = true := by decide +kernel
theorem piece325632 : runs file79 part79 325632 16 = true := by decide +kernel
theorem piece326656 : runs file79 part79 326656 16 = true := by decide +kernel
theorem piece327680 : runs file80 part80 327680 16 = true := by decide +kernel
theorem piece328704 : runs file80 part80 328704 16 = true := by decide +kernel
theorem piece329728 : runs file80 part80 329728 16 = true := by decide +kernel

end SharedChecks
