import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part014
import Growth1324.Upper.Data.Copies.WindowFiles.Part015

/-! Copy tests of blocks 246784 to 259071 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece246784 : runs file60 part60 246784 16 = true := by decide +kernel
theorem piece247808 : runs file60 part60 247808 16 = true := by decide +kernel
theorem piece248832 : runs file60 part60 248832 16 = true := by decide +kernel
theorem piece249856 : runs file61 part61 249856 16 = true := by decide +kernel
theorem piece250880 : runs file61 part61 250880 16 = true := by decide +kernel
theorem piece251904 : runs file61 part61 251904 16 = true := by decide +kernel
theorem piece252928 : runs file61 part61 252928 16 = true := by decide +kernel
theorem piece253952 : runs file62 part62 253952 16 = true := by decide +kernel
theorem piece254976 : runs file62 part62 254976 16 = true := by decide +kernel
theorem piece256000 : runs file62 part62 256000 16 = true := by decide +kernel
theorem piece257024 : runs file62 part62 257024 16 = true := by decide +kernel
theorem piece258048 : runs file63 part63 258048 16 = true := by decide +kernel

end SharedChecks
