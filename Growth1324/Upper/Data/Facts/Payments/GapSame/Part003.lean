import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 6144 to 8191 against the feature bank. -/

namespace GapColumns

theorem same12 : rowsSame GapReal.row features 96 8 = true := by decide +kernel
theorem same13 : rowsSame GapReal.row features 104 8 = true := by decide +kernel
theorem same14 : rowsSame GapReal.row features 112 8 = true := by decide +kernel
theorem same15 : rowsSame GapReal.row features 120 8 = true := by decide +kernel

theorem equal3 : Equal 6144 8192 :=
  (equal_of same12 (a := 6144) (b := 6656) rfl rfl).append <|
  (equal_of same13 (a := 6656) (b := 7168) rfl rfl).append <|
  (equal_of same14 (a := 7168) (b := 7680) rfl rfl).append <|
  equal_of same15 (a := 7680) (b := 8192) rfl rfl

end GapColumns
