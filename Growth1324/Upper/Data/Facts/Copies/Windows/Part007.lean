import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part002
import Growth1324.Upper.Data.Copies.WindowFiles.Part003

/-! Copy tests of blocks 30720 to 44031 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece030720 : runs file07 part07 30720 16 = true := by decide +kernel
theorem piece031744 : runs file07 part07 31744 16 = true := by decide +kernel
theorem piece032768 : runs file08 part08 32768 16 = true := by decide +kernel
theorem piece033792 : runs file08 part08 33792 16 = true := by decide +kernel
theorem piece034816 : runs file08 part08 34816 16 = true := by decide +kernel
theorem piece035840 : runs file08 part08 35840 16 = true := by decide +kernel
theorem piece036864 : runs file09 part09 36864 16 = true := by decide +kernel
theorem piece037888 : runs file09 part09 37888 16 = true := by decide +kernel
theorem piece038912 : runs file09 part09 38912 16 = true := by decide +kernel
theorem piece039936 : runs file09 part09 39936 16 = true := by decide +kernel
theorem piece040960 : runs file10 part10 40960 16 = true := by decide +kernel
theorem piece041984 : runs file10 part10 41984 16 = true := by decide +kernel
theorem piece043008 : runs file10 part10 43008 16 = true := by decide +kernel

end SharedChecks
