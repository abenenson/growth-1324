import Growth1324.Upper.Check.Rows.Copies.Shared.BlockRange
import Growth1324.Upper.Data.Copies.WindowFiles.Part021

/-! Copy tests of blocks 363520 to 374655 on the real records. -/
namespace SharedChecks
open SharedRead SharedRead.Family

theorem piece363520 : runs file88 part88 363520 16 = true := by decide +kernel
theorem piece364544 : runs file89 part89 364544 16 = true := by decide +kernel
theorem piece365568 : runs file89 part89 365568 16 = true := by decide +kernel
theorem piece366592 : runs file89 part89 366592 16 = true := by decide +kernel
theorem piece367616 : runs file89 part89 367616 16 = true := by decide +kernel
theorem piece368640 : runs file90 part90 368640 16 = true := by decide +kernel
theorem piece369664 : runs file90 part90 369664 16 = true := by decide +kernel
theorem piece370688 : runs file90 part90 370688 16 = true := by decide +kernel
theorem piece371712 : runs file90 part90 371712 16 = true := by decide +kernel
theorem piece372736 : runs file91 part91 372736 16 = true := by decide +kernel
theorem piece373760 : runs file91 part91 373760 7 = true := by decide +kernel
theorem piece374208 : runs file91 part91 374208 7 = true := by decide +kernel

end SharedChecks
