import Growth1324.Upper.Check.Payments.Columns.Gap.SameRanges

/-! The feature rows of sites 8192 to 10239 against the feature bank. -/

namespace GapColumns

theorem same16 : rowsSame GapReal.row features 128 8 = true := by decide +kernel
theorem same17 : rowsSame GapReal.row features 136 8 = true := by decide +kernel
theorem same18 : rowsSame GapReal.row features 144 8 = true := by decide +kernel
theorem same19 : rowsSame GapReal.row features 152 8 = true := by decide +kernel

theorem equal4 : Equal 8192 10240 :=
  (equal_of same16 (a := 8192) (b := 8704) rfl rfl).append <|
  (equal_of same17 (a := 8704) (b := 9216) rfl rfl).append <|
  (equal_of same18 (a := 9216) (b := 9728) rfl rfl).append <|
  equal_of same19 (a := 9728) (b := 10240) rfl rfl

end GapColumns
