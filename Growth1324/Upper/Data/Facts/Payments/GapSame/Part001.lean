import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 2048 to 4095 against the feature bank. -/

namespace GapColumns

theorem same4 : rowsSame GapReal.row features 32 8 = true := by decide +kernel
theorem same5 : rowsSame GapReal.row features 40 8 = true := by decide +kernel
theorem same6 : rowsSame GapReal.row features 48 8 = true := by decide +kernel
theorem same7 : rowsSame GapReal.row features 56 8 = true := by decide +kernel

theorem equal1 : Equal 2048 4096 :=
  (equal_of same4 (a := 2048) (b := 2560) rfl rfl).append <|
  (equal_of same5 (a := 2560) (b := 3072) rfl rfl).append <|
  (equal_of same6 (a := 3072) (b := 3584) rfl rfl).append <|
  equal_of same7 (a := 3584) (b := 4096) rfl rfl

end GapColumns
