import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 16384 to 16795 against the feature bank. -/

namespace GapColumns

theorem same32 : rowsSame GapReal.row features 256 7 = true := by decide +kernel

theorem equal8 : Equal 16384 16832 :=
  equal_of same32 (a := 16384) (b := 16832) rfl rfl

end GapColumns
