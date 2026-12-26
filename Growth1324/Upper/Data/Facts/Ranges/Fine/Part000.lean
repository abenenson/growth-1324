import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 0 to 1023 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt0 : fineSpan 0 = true := by decide +kernel
theorem fineAt1 : fineSpan 1 = true := by decide +kernel
theorem fineAt2 : fineSpan 2 = true := by decide +kernel
theorem fineAt3 : fineSpan 3 = true := by decide +kernel
theorem fineAt4 : fineSpan 4 = true := by decide +kernel
theorem fineAt5 : fineSpan 5 = true := by decide +kernel
theorem fineAt6 : fineSpan 6 = true := by decide +kernel
theorem fineAt7 : fineSpan 7 = true := by decide +kernel
theorem fineAt8 : fineSpan 8 = true := by decide +kernel
theorem fineAt9 : fineSpan 9 = true := by decide +kernel
theorem fineAt10 : fineSpan 10 = true := by decide +kernel
theorem fineAt11 : fineSpan 11 = true := by decide +kernel
theorem fineAt12 : fineSpan 12 = true := by decide +kernel
theorem fineAt13 : fineSpan 13 = true := by decide +kernel
theorem fineAt14 : fineSpan 14 = true := by decide +kernel
theorem fineAt15 : fineSpan 15 = true := by decide +kernel
theorem fineAt16 : fineSpan 16 = true := by decide +kernel
theorem fineAt17 : fineSpan 17 = true := by decide +kernel
theorem fineAt18 : fineSpan 18 = true := by decide +kernel
theorem fineAt19 : fineSpan 19 = true := by decide +kernel
theorem fineAt20 : fineSpan 20 = true := by decide +kernel
theorem fineAt21 : fineSpan 21 = true := by decide +kernel
theorem fineAt22 : fineSpan 22 = true := by decide +kernel
theorem fineAt23 : fineSpan 23 = true := by decide +kernel
theorem fineAt24 : fineSpan 24 = true := by decide +kernel
theorem fineAt25 : fineSpan 25 = true := by decide +kernel
theorem fineAt26 : fineSpan 26 = true := by decide +kernel
theorem fineAt27 : fineSpan 27 = true := by decide +kernel
theorem fineAt28 : fineSpan 28 = true := by decide +kernel
theorem fineAt29 : fineSpan 29 = true := by decide +kernel
theorem fineAt30 : fineSpan 30 = true := by decide +kernel
theorem fineAt31 : fineSpan 31 = true := by decide +kernel

theorem fine_00 : ∀ q, q < 32 → fineSpan (0+q) = true
  | 0, _ => fineAt0 | 1, _ => fineAt1 | 2, _ => fineAt2
  | 3, _ => fineAt3 | 4, _ => fineAt4 | 5, _ => fineAt5
  | 6, _ => fineAt6 | 7, _ => fineAt7 | 8, _ => fineAt8
  | 9, _ => fineAt9 | 10, _ => fineAt10 | 11, _ => fineAt11
  | 12, _ => fineAt12 | 13, _ => fineAt13 | 14, _ => fineAt14
  | 15, _ => fineAt15 | 16, _ => fineAt16 | 17, _ => fineAt17
  | 18, _ => fineAt18 | 19, _ => fineAt19 | 20, _ => fineAt20
  | 21, _ => fineAt21 | 22, _ => fineAt22 | 23, _ => fineAt23
  | 24, _ => fineAt24 | 25, _ => fineAt25 | 26, _ => fineAt26
  | 27, _ => fineAt27 | 28, _ => fineAt28 | 29, _ => fineAt29
  | 30, _ => fineAt30 | 31, _ => fineAt31
  | q+32, h => absurd h (by omega)

end RealTables
