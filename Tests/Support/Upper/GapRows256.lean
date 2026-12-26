import Tests.Support.Upper.GapRows64

/-! The stored rows of states 64 to 255, in three theorems of 64 states.
`Tests.Support.Upper.GapRowsJoin` joins them with `Tests.Support.Upper.GapRows64`. -/
set_option Elab.async false
namespace GapReal
open GapRow

theorem rows1 : rowsOK row path first 64 64 = true := by decide +kernel
theorem rows2 : rowsOK row path first 128 64 = true := by decide +kernel
theorem rows3 : rowsOK row path first 192 64 = true := by decide +kernel

end GapReal
