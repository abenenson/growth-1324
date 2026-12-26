import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part003

/-! Copy tests of blocks 44032 to 57343 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece044032 : runs file10 part10 44032 16 = true := by decide +kernel
theorem piece045056 : runs file11 part11 45056 16 = true := by decide +kernel
theorem piece046080 : runs file11 part11 46080 16 = true := by decide +kernel
theorem piece047104 : runs file11 part11 47104 16 = true := by decide +kernel
theorem piece048128 : runs file11 part11 48128 16 = true := by decide +kernel
theorem piece049152 : runs file12 part12 49152 16 = true := by decide +kernel
theorem piece050176 : runs file12 part12 50176 16 = true := by decide +kernel
theorem piece051200 : runs file12 part12 51200 16 = true := by decide +kernel
theorem piece052224 : runs file12 part12 52224 16 = true := by decide +kernel
theorem piece053248 : runs file13 part13 53248 16 = true := by decide +kernel
theorem piece054272 : runs file13 part13 54272 16 = true := by decide +kernel
theorem piece055296 : runs file13 part13 55296 16 = true := by decide +kernel
theorem piece056320 : runs file13 part13 56320 16 = true := by decide +kernel

end SharedChecks
