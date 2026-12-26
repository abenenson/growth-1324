import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Check.Payments.Columns.Gap.GapBlocks

/-! The stored rows of states 0 to 63 pass `rowsOK`. -/
set_option Elab.async false
namespace GapReal
open GapRow

theorem rows0 : rowsOK row path first 0 64 = true := by decide +kernel

end GapReal
