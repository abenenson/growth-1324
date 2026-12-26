import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 2048 to 3071 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt64 : coarseSpan 64 = true := by decide +kernel
theorem coarseAt65 : coarseSpan 65 = true := by decide +kernel
theorem coarseAt66 : coarseSpan 66 = true := by decide +kernel
theorem coarseAt67 : coarseSpan 67 = true := by decide +kernel
theorem coarseAt68 : coarseSpan 68 = true := by decide +kernel
theorem coarseAt69 : coarseSpan 69 = true := by decide +kernel
theorem coarseAt70 : coarseSpan 70 = true := by decide +kernel
theorem coarseAt71 : coarseSpan 71 = true := by decide +kernel
theorem coarseAt72 : coarseSpan 72 = true := by decide +kernel
theorem coarseAt73 : coarseSpan 73 = true := by decide +kernel
theorem coarseAt74 : coarseSpan 74 = true := by decide +kernel
theorem coarseAt75 : coarseSpan 75 = true := by decide +kernel
theorem coarseAt76 : coarseSpan 76 = true := by decide +kernel
theorem coarseAt77 : coarseSpan 77 = true := by decide +kernel
theorem coarseAt78 : coarseSpan 78 = true := by decide +kernel
theorem coarseAt79 : coarseSpan 79 = true := by decide +kernel
theorem coarseAt80 : coarseSpan 80 = true := by decide +kernel
theorem coarseAt81 : coarseSpan 81 = true := by decide +kernel
theorem coarseAt82 : coarseSpan 82 = true := by decide +kernel
theorem coarseAt83 : coarseSpan 83 = true := by decide +kernel
theorem coarseAt84 : coarseSpan 84 = true := by decide +kernel
theorem coarseAt85 : coarseSpan 85 = true := by decide +kernel
theorem coarseAt86 : coarseSpan 86 = true := by decide +kernel
theorem coarseAt87 : coarseSpan 87 = true := by decide +kernel
theorem coarseAt88 : coarseSpan 88 = true := by decide +kernel
theorem coarseAt89 : coarseSpan 89 = true := by decide +kernel
theorem coarseAt90 : coarseSpan 90 = true := by decide +kernel
theorem coarseAt91 : coarseSpan 91 = true := by decide +kernel
theorem coarseAt92 : coarseSpan 92 = true := by decide +kernel
theorem coarseAt93 : coarseSpan 93 = true := by decide +kernel
theorem coarseAt94 : coarseSpan 94 = true := by decide +kernel
theorem coarseAt95 : coarseSpan 95 = true := by decide +kernel

theorem coarse_02 : ∀ q, q < 32 → coarseSpan (64+q) = true
  | 0, _ => coarseAt64 | 1, _ => coarseAt65 | 2, _ => coarseAt66
  | 3, _ => coarseAt67 | 4, _ => coarseAt68 | 5, _ => coarseAt69
  | 6, _ => coarseAt70 | 7, _ => coarseAt71 | 8, _ => coarseAt72
  | 9, _ => coarseAt73 | 10, _ => coarseAt74 | 11, _ => coarseAt75
  | 12, _ => coarseAt76 | 13, _ => coarseAt77 | 14, _ => coarseAt78
  | 15, _ => coarseAt79 | 16, _ => coarseAt80 | 17, _ => coarseAt81
  | 18, _ => coarseAt82 | 19, _ => coarseAt83 | 20, _ => coarseAt84
  | 21, _ => coarseAt85 | 22, _ => coarseAt86 | 23, _ => coarseAt87
  | 24, _ => coarseAt88 | 25, _ => coarseAt89 | 26, _ => coarseAt90
  | 27, _ => coarseAt91 | 28, _ => coarseAt92 | 29, _ => coarseAt93
  | 30, _ => coarseAt94 | 31, _ => coarseAt95
  | q+32, h => absurd h (by omega)

end RealTables
