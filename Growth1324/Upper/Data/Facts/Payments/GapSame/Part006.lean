import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 12288 to 14335 against the feature bank. -/

namespace GapColumns

theorem same24 : rowsSame GapReal.row features 192 8 = true := by decide +kernel
theorem same25 : rowsSame GapReal.row features 200 8 = true := by decide +kernel
theorem same26 : rowsSame GapReal.row features 208 8 = true := by decide +kernel
theorem same27 : rowsSame GapReal.row features 216 8 = true := by decide +kernel

theorem equal6 : Equal 12288 14336 :=
  (equal_of same24 (a := 12288) (b := 12800) rfl rfl).append <|
  (equal_of same25 (a := 12800) (b := 13312) rfl rfl).append <|
  (equal_of same26 (a := 13312) (b := 13824) rfl rfl).append <|
  equal_of same27 (a := 13824) (b := 14336) rfl rfl

end GapColumns
