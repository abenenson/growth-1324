import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 2048 to 3071 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt64 : fineSpan 64 = true := by decide +kernel
theorem fineAt65 : fineSpan 65 = true := by decide +kernel
theorem fineAt66 : fineSpan 66 = true := by decide +kernel
theorem fineAt67 : fineSpan 67 = true := by decide +kernel
theorem fineAt68 : fineSpan 68 = true := by decide +kernel
theorem fineAt69 : fineSpan 69 = true := by decide +kernel
theorem fineAt70 : fineSpan 70 = true := by decide +kernel
theorem fineAt71 : fineSpan 71 = true := by decide +kernel
theorem fineAt72 : fineSpan 72 = true := by decide +kernel
theorem fineAt73 : fineSpan 73 = true := by decide +kernel
theorem fineAt74 : fineSpan 74 = true := by decide +kernel
theorem fineAt75 : fineSpan 75 = true := by decide +kernel
theorem fineAt76 : fineSpan 76 = true := by decide +kernel
theorem fineAt77 : fineSpan 77 = true := by decide +kernel
theorem fineAt78 : fineSpan 78 = true := by decide +kernel
theorem fineAt79 : fineSpan 79 = true := by decide +kernel
theorem fineAt80 : fineSpan 80 = true := by decide +kernel
theorem fineAt81 : fineSpan 81 = true := by decide +kernel
theorem fineAt82 : fineSpan 82 = true := by decide +kernel
theorem fineAt83 : fineSpan 83 = true := by decide +kernel
theorem fineAt84 : fineSpan 84 = true := by decide +kernel
theorem fineAt85 : fineSpan 85 = true := by decide +kernel
theorem fineAt86 : fineSpan 86 = true := by decide +kernel
theorem fineAt87 : fineSpan 87 = true := by decide +kernel
theorem fineAt88 : fineSpan 88 = true := by decide +kernel
theorem fineAt89 : fineSpan 89 = true := by decide +kernel
theorem fineAt90 : fineSpan 90 = true := by decide +kernel
theorem fineAt91 : fineSpan 91 = true := by decide +kernel
theorem fineAt92 : fineSpan 92 = true := by decide +kernel
theorem fineAt93 : fineSpan 93 = true := by decide +kernel
theorem fineAt94 : fineSpan 94 = true := by decide +kernel
theorem fineAt95 : fineSpan 95 = true := by decide +kernel

theorem fine_02 : ∀ q, q < 32 → fineSpan (64+q) = true
  | 0, _ => fineAt64 | 1, _ => fineAt65 | 2, _ => fineAt66
  | 3, _ => fineAt67 | 4, _ => fineAt68 | 5, _ => fineAt69
  | 6, _ => fineAt70 | 7, _ => fineAt71 | 8, _ => fineAt72
  | 9, _ => fineAt73 | 10, _ => fineAt74 | 11, _ => fineAt75
  | 12, _ => fineAt76 | 13, _ => fineAt77 | 14, _ => fineAt78
  | 15, _ => fineAt79 | 16, _ => fineAt80 | 17, _ => fineAt81
  | 18, _ => fineAt82 | 19, _ => fineAt83 | 20, _ => fineAt84
  | 21, _ => fineAt85 | 22, _ => fineAt86 | 23, _ => fineAt87
  | 24, _ => fineAt88 | 25, _ => fineAt89 | 26, _ => fineAt90
  | 27, _ => fineAt91 | 28, _ => fineAt92 | 29, _ => fineAt93
  | 30, _ => fineAt94 | 31, _ => fineAt95
  | q+32, h => absurd h (by omega)

end RealTables
