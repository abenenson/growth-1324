import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 0 to 1023 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt0 : coarseSpan 0 = true := by decide +kernel
theorem coarseAt1 : coarseSpan 1 = true := by decide +kernel
theorem coarseAt2 : coarseSpan 2 = true := by decide +kernel
theorem coarseAt3 : coarseSpan 3 = true := by decide +kernel
theorem coarseAt4 : coarseSpan 4 = true := by decide +kernel
theorem coarseAt5 : coarseSpan 5 = true := by decide +kernel
theorem coarseAt6 : coarseSpan 6 = true := by decide +kernel
theorem coarseAt7 : coarseSpan 7 = true := by decide +kernel
theorem coarseAt8 : coarseSpan 8 = true := by decide +kernel
theorem coarseAt9 : coarseSpan 9 = true := by decide +kernel
theorem coarseAt10 : coarseSpan 10 = true := by decide +kernel
theorem coarseAt11 : coarseSpan 11 = true := by decide +kernel
theorem coarseAt12 : coarseSpan 12 = true := by decide +kernel
theorem coarseAt13 : coarseSpan 13 = true := by decide +kernel
theorem coarseAt14 : coarseSpan 14 = true := by decide +kernel
theorem coarseAt15 : coarseSpan 15 = true := by decide +kernel
theorem coarseAt16 : coarseSpan 16 = true := by decide +kernel
theorem coarseAt17 : coarseSpan 17 = true := by decide +kernel
theorem coarseAt18 : coarseSpan 18 = true := by decide +kernel
theorem coarseAt19 : coarseSpan 19 = true := by decide +kernel
theorem coarseAt20 : coarseSpan 20 = true := by decide +kernel
theorem coarseAt21 : coarseSpan 21 = true := by decide +kernel
theorem coarseAt22 : coarseSpan 22 = true := by decide +kernel
theorem coarseAt23 : coarseSpan 23 = true := by decide +kernel
theorem coarseAt24 : coarseSpan 24 = true := by decide +kernel
theorem coarseAt25 : coarseSpan 25 = true := by decide +kernel
theorem coarseAt26 : coarseSpan 26 = true := by decide +kernel
theorem coarseAt27 : coarseSpan 27 = true := by decide +kernel
theorem coarseAt28 : coarseSpan 28 = true := by decide +kernel
theorem coarseAt29 : coarseSpan 29 = true := by decide +kernel
theorem coarseAt30 : coarseSpan 30 = true := by decide +kernel
theorem coarseAt31 : coarseSpan 31 = true := by decide +kernel

theorem coarse_00 : ∀ q, q < 32 → coarseSpan (0+q) = true
  | 0, _ => coarseAt0 | 1, _ => coarseAt1 | 2, _ => coarseAt2
  | 3, _ => coarseAt3 | 4, _ => coarseAt4 | 5, _ => coarseAt5
  | 6, _ => coarseAt6 | 7, _ => coarseAt7 | 8, _ => coarseAt8
  | 9, _ => coarseAt9 | 10, _ => coarseAt10 | 11, _ => coarseAt11
  | 12, _ => coarseAt12 | 13, _ => coarseAt13 | 14, _ => coarseAt14
  | 15, _ => coarseAt15 | 16, _ => coarseAt16 | 17, _ => coarseAt17
  | 18, _ => coarseAt18 | 19, _ => coarseAt19 | 20, _ => coarseAt20
  | 21, _ => coarseAt21 | 22, _ => coarseAt22 | 23, _ => coarseAt23
  | 24, _ => coarseAt24 | 25, _ => coarseAt25 | 26, _ => coarseAt26
  | 27, _ => coarseAt27 | 28, _ => coarseAt28 | 29, _ => coarseAt29
  | 30, _ => coarseAt30 | 31, _ => coarseAt31
  | q+32, h => absurd h (by omega)

end RealTables
