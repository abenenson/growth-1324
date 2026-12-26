import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part017
import Growth1324.Upper.Data.Copies.WindowFiles.Part018

/-! Copy tests of blocks 296896 to 304127 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece296896 : runs file72 part72 296896 16 = true := by decide +kernel
theorem piece297920 : runs file72 part72 297920 9 = true := by decide +kernel
theorem piece298496 : runs file72 part72 298496 8 = true := by decide +kernel
theorem piece299008 : runs file73 part73 299008 14 = true := by decide +kernel
theorem piece299904 : runs file73 part73 299904 16 = true := by decide +kernel
theorem piece300928 : runs file73 part73 300928 16 = true := by decide +kernel
theorem piece301952 : runs file73 part73 301952 16 = true := by decide +kernel
theorem piece302976 : runs file73 part73 302976 2 = true := by decide +kernel
theorem piece303104 : runs file74 part74 303104 16 = true := by decide +kernel

end SharedChecks
