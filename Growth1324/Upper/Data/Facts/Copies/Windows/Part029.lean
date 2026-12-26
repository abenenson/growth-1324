import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part012

/-! Copy tests of blocks 200320 to 210943 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece200320 : runs file48 part48 200320 6 = true := by decide +kernel
theorem piece200704 : runs file49 part49 200704 16 = true := by decide +kernel
theorem piece201728 : runs file49 part49 201728 16 = true := by decide +kernel
theorem piece202752 : runs file49 part49 202752 16 = true := by decide +kernel
theorem piece203776 : runs file49 part49 203776 16 = true := by decide +kernel
theorem piece204800 : runs file50 part50 204800 16 = true := by decide +kernel
theorem piece205824 : runs file50 part50 205824 16 = true := by decide +kernel
theorem piece206848 : runs file50 part50 206848 16 = true := by decide +kernel
theorem piece207872 : runs file50 part50 207872 16 = true := by decide +kernel
theorem piece208896 : runs file51 part51 208896 16 = true := by decide +kernel
theorem piece209920 : runs file51 part51 209920 16 = true := by decide +kernel

end SharedChecks
