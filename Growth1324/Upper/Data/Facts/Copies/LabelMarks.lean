import Growth1324.Upper.Check.Rows.Copies.Shared.BlockTest
import Growth1324.Upper.Data.Copies.LabelWindowFiles

/-! All 6919 label marks are stored, and none is set. -/
namespace SharedChecks
open SharedRead

theorem marks_quiet : quiet records markParts 0 6919 = true := by decide +kernel

end SharedChecks
