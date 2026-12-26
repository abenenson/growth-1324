import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 14336 to 16383 against the feature bank. -/

namespace GapColumns

theorem same28 : rowsSame GapReal.row features 224 8 = true := by decide +kernel
theorem same29 : rowsSame GapReal.row features 232 8 = true := by decide +kernel
theorem same30 : rowsSame GapReal.row features 240 8 = true := by decide +kernel
theorem same31 : rowsSame GapReal.row features 248 8 = true := by decide +kernel

theorem equal7 : Equal 14336 16384 :=
  (equal_of same28 (a := 14336) (b := 14848) rfl rfl).append <|
  (equal_of same29 (a := 14848) (b := 15360) rfl rfl).append <|
  (equal_of same30 (a := 15360) (b := 15872) rfl rfl).append <|
  equal_of same31 (a := 15872) (b := 16384) rfl rfl

end GapColumns
