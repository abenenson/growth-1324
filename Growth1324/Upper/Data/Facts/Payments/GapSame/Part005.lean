import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 10240 to 12287 against the feature bank. -/

namespace GapColumns

theorem same20 : rowsSame GapReal.row features 160 8 = true := by decide +kernel
theorem same21 : rowsSame GapReal.row features 168 8 = true := by decide +kernel
theorem same22 : rowsSame GapReal.row features 176 8 = true := by decide +kernel
theorem same23 : rowsSame GapReal.row features 184 8 = true := by decide +kernel

theorem equal5 : Equal 10240 12288 :=
  (equal_of same20 (a := 10240) (b := 10752) rfl rfl).append <|
  (equal_of same21 (a := 10752) (b := 11264) rfl rfl).append <|
  (equal_of same22 (a := 11264) (b := 11776) rfl rfl).append <|
  equal_of same23 (a := 11776) (b := 12288) rfl rfl

end GapColumns
