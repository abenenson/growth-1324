import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part002

/-! Copy tests of blocks 17792 to 30719 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece017792 : runs file04 part04 17792 16 = true := by decide +kernel
theorem piece018816 : runs file04 part04 18816 16 = true := by decide +kernel
theorem piece019840 : runs file04 part04 19840 10 = true := by decide +kernel
theorem piece020480 : runs file05 part05 20480 16 = true := by decide +kernel
theorem piece021504 : runs file05 part05 21504 16 = true := by decide +kernel
theorem piece022528 : runs file05 part05 22528 16 = true := by decide +kernel
theorem piece023552 : runs file05 part05 23552 16 = true := by decide +kernel
theorem piece024576 : runs file06 part06 24576 16 = true := by decide +kernel
theorem piece025600 : runs file06 part06 25600 16 = true := by decide +kernel
theorem piece026624 : runs file06 part06 26624 16 = true := by decide +kernel
theorem piece027648 : runs file06 part06 27648 16 = true := by decide +kernel
theorem piece028672 : runs file07 part07 28672 16 = true := by decide +kernel
theorem piece029696 : runs file07 part07 29696 16 = true := by decide +kernel

end SharedChecks
