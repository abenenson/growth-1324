import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 1024 to 2047 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt32 : fineSpan 32 = true := by decide +kernel
theorem fineAt33 : fineSpan 33 = true := by decide +kernel
theorem fineAt34 : fineSpan 34 = true := by decide +kernel
theorem fineAt35 : fineSpan 35 = true := by decide +kernel
theorem fineAt36 : fineSpan 36 = true := by decide +kernel
theorem fineAt37 : fineSpan 37 = true := by decide +kernel
theorem fineAt38 : fineSpan 38 = true := by decide +kernel
theorem fineAt39 : fineSpan 39 = true := by decide +kernel
theorem fineAt40 : fineSpan 40 = true := by decide +kernel
theorem fineAt41 : fineSpan 41 = true := by decide +kernel
theorem fineAt42 : fineSpan 42 = true := by decide +kernel
theorem fineAt43 : fineSpan 43 = true := by decide +kernel
theorem fineAt44 : fineSpan 44 = true := by decide +kernel
theorem fineAt45 : fineSpan 45 = true := by decide +kernel
theorem fineAt46 : fineSpan 46 = true := by decide +kernel
theorem fineAt47 : fineSpan 47 = true := by decide +kernel
theorem fineAt48 : fineSpan 48 = true := by decide +kernel
theorem fineAt49 : fineSpan 49 = true := by decide +kernel
theorem fineAt50 : fineSpan 50 = true := by decide +kernel
theorem fineAt51 : fineSpan 51 = true := by decide +kernel
theorem fineAt52 : fineSpan 52 = true := by decide +kernel
theorem fineAt53 : fineSpan 53 = true := by decide +kernel
theorem fineAt54 : fineSpan 54 = true := by decide +kernel
theorem fineAt55 : fineSpan 55 = true := by decide +kernel
theorem fineAt56 : fineSpan 56 = true := by decide +kernel
theorem fineAt57 : fineSpan 57 = true := by decide +kernel
theorem fineAt58 : fineSpan 58 = true := by decide +kernel
theorem fineAt59 : fineSpan 59 = true := by decide +kernel
theorem fineAt60 : fineSpan 60 = true := by decide +kernel
theorem fineAt61 : fineSpan 61 = true := by decide +kernel
theorem fineAt62 : fineSpan 62 = true := by decide +kernel
theorem fineAt63 : fineSpan 63 = true := by decide +kernel

theorem fine_01 : ∀ q, q < 32 → fineSpan (32+q) = true
  | 0, _ => fineAt32 | 1, _ => fineAt33 | 2, _ => fineAt34
  | 3, _ => fineAt35 | 4, _ => fineAt36 | 5, _ => fineAt37
  | 6, _ => fineAt38 | 7, _ => fineAt39 | 8, _ => fineAt40
  | 9, _ => fineAt41 | 10, _ => fineAt42 | 11, _ => fineAt43
  | 12, _ => fineAt44 | 13, _ => fineAt45 | 14, _ => fineAt46
  | 15, _ => fineAt47 | 16, _ => fineAt48 | 17, _ => fineAt49
  | 18, _ => fineAt50 | 19, _ => fineAt51 | 20, _ => fineAt52
  | 21, _ => fineAt53 | 22, _ => fineAt54 | 23, _ => fineAt55
  | 24, _ => fineAt56 | 25, _ => fineAt57 | 26, _ => fineAt58
  | 27, _ => fineAt59 | 28, _ => fineAt60 | 29, _ => fineAt61
  | 30, _ => fineAt62 | 31, _ => fineAt63
  | q+32, h => absurd h (by omega)

end RealTables
