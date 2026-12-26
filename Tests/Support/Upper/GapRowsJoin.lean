import Tests.Support.Upper.GapRows256

/-! The row checks of states 0 to 255 as one block. They serve all 26 columns. The block sizes are
given, so that nothing is unfolded to find them. -/
set_option Elab.async false
namespace GapReal
open GapRow

theorem rows_low : rowsOK row path first 0 (64+64) = true :=
  rows_append (a := 0) (m := 64) (k := 64) rows0 rows1
theorem rows_high : rowsOK row path first 128 (64+64) = true :=
  rows_append (a := 128) (m := 64) (k := 64) rows2 rows3
theorem rows256 : rowsOK row path first 0 256 = true :=
  rows_append (a := 0) (m := 128) (k := 128) rows_low rows_high

end GapReal
