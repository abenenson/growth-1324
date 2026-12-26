import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 4096 to 6143 against the feature bank. -/

namespace GapColumns

theorem same8 : rowsSame GapReal.row features 64 8 = true := by decide +kernel
theorem same9 : rowsSame GapReal.row features 72 8 = true := by decide +kernel
theorem same10 : rowsSame GapReal.row features 80 8 = true := by decide +kernel
theorem same11 : rowsSame GapReal.row features 88 8 = true := by decide +kernel

theorem equal2 : Equal 4096 6144 :=
  (equal_of same8 (a := 4096) (b := 4608) rfl rfl).append <|
  (equal_of same9 (a := 4608) (b := 5120) rfl rfl).append <|
  (equal_of same10 (a := 5120) (b := 5632) rfl rfl).append <|
  equal_of same11 (a := 5632) (b := 6144) rfl rfl

end GapColumns
