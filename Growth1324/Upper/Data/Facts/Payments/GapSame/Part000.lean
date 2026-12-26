import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 0 to 2047 against the feature bank. -/

namespace GapColumns

theorem same0 : rowsSame GapReal.row features 0 8 = true := by decide +kernel
theorem same1 : rowsSame GapReal.row features 8 8 = true := by decide +kernel
theorem same2 : rowsSame GapReal.row features 16 8 = true := by decide +kernel
theorem same3 : rowsSame GapReal.row features 24 8 = true := by decide +kernel

theorem equal0 : Equal 0 2048 :=
  (equal_of same0 (a := 0) (b := 512) rfl rfl).append <|
  (equal_of same1 (a := 512) (b := 1024) rfl rfl).append <|
  (equal_of same2 (a := 1024) (b := 1536) rfl rfl).append <|
  equal_of same3 (a := 1536) (b := 2048) rfl rfl

end GapColumns
