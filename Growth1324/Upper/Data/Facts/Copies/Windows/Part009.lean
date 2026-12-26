import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part003

/-! Copy tests of blocks 57344 to 70655 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece057344 : runs file14 part14 57344 16 = true := by decide +kernel
theorem piece058368 : runs file14 part14 58368 16 = true := by decide +kernel
theorem piece059392 : runs file14 part14 59392 16 = true := by decide +kernel
theorem piece060416 : runs file14 part14 60416 16 = true := by decide +kernel
theorem piece061440 : runs file15 part15 61440 16 = true := by decide +kernel
theorem piece062464 : runs file15 part15 62464 16 = true := by decide +kernel
theorem piece063488 : runs file15 part15 63488 16 = true := by decide +kernel
theorem piece064512 : runs file15 part15 64512 16 = true := by decide +kernel
theorem piece065536 : runs file16 part16 65536 16 = true := by decide +kernel
theorem piece066560 : runs file16 part16 66560 16 = true := by decide +kernel
theorem piece067584 : runs file16 part16 67584 16 = true := by decide +kernel
theorem piece068608 : runs file16 part16 68608 16 = true := by decide +kernel
theorem piece069632 : runs file17 part17 69632 16 = true := by decide +kernel

end SharedChecks
