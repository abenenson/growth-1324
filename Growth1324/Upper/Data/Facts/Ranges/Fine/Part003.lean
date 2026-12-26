import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 3072 to 4095 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt96 : fineSpan 96 = true := by decide +kernel
theorem fineAt97 : fineSpan 97 = true := by decide +kernel
theorem fineAt98 : fineSpan 98 = true := by decide +kernel
theorem fineAt99 : fineSpan 99 = true := by decide +kernel
theorem fineAt100 : fineSpan 100 = true := by decide +kernel
theorem fineAt101 : fineSpan 101 = true := by decide +kernel
theorem fineAt102 : fineSpan 102 = true := by decide +kernel
theorem fineAt103 : fineSpan 103 = true := by decide +kernel
theorem fineAt104 : fineSpan 104 = true := by decide +kernel
theorem fineAt105 : fineSpan 105 = true := by decide +kernel
theorem fineAt106 : fineSpan 106 = true := by decide +kernel
theorem fineAt107 : fineSpan 107 = true := by decide +kernel
theorem fineAt108 : fineSpan 108 = true := by decide +kernel
theorem fineAt109 : fineSpan 109 = true := by decide +kernel
theorem fineAt110 : fineSpan 110 = true := by decide +kernel
theorem fineAt111 : fineSpan 111 = true := by decide +kernel
theorem fineAt112 : fineSpan 112 = true := by decide +kernel
theorem fineAt113 : fineSpan 113 = true := by decide +kernel
theorem fineAt114 : fineSpan 114 = true := by decide +kernel
theorem fineAt115 : fineSpan 115 = true := by decide +kernel
theorem fineAt116 : fineSpan 116 = true := by decide +kernel
theorem fineAt117 : fineSpan 117 = true := by decide +kernel
theorem fineAt118 : fineSpan 118 = true := by decide +kernel
theorem fineAt119 : fineSpan 119 = true := by decide +kernel
theorem fineAt120 : fineSpan 120 = true := by decide +kernel
theorem fineAt121 : fineSpan 121 = true := by decide +kernel
theorem fineAt122 : fineSpan 122 = true := by decide +kernel
theorem fineAt123 : fineSpan 123 = true := by decide +kernel
theorem fineAt124 : fineSpan 124 = true := by decide +kernel
theorem fineAt125 : fineSpan 125 = true := by decide +kernel
theorem fineAt126 : fineSpan 126 = true := by decide +kernel
theorem fineAt127 : fineSpan 127 = true := by decide +kernel

theorem fine_03 : ∀ q, q < 32 → fineSpan (96+q) = true
  | 0, _ => fineAt96 | 1, _ => fineAt97 | 2, _ => fineAt98
  | 3, _ => fineAt99 | 4, _ => fineAt100 | 5, _ => fineAt101
  | 6, _ => fineAt102 | 7, _ => fineAt103 | 8, _ => fineAt104
  | 9, _ => fineAt105 | 10, _ => fineAt106 | 11, _ => fineAt107
  | 12, _ => fineAt108 | 13, _ => fineAt109 | 14, _ => fineAt110
  | 15, _ => fineAt111 | 16, _ => fineAt112 | 17, _ => fineAt113
  | 18, _ => fineAt114 | 19, _ => fineAt115 | 20, _ => fineAt116
  | 21, _ => fineAt117 | 22, _ => fineAt118 | 23, _ => fineAt119
  | 24, _ => fineAt120 | 25, _ => fineAt121 | 26, _ => fineAt122
  | 27, _ => fineAt123 | 28, _ => fineAt124 | 29, _ => fineAt125
  | 30, _ => fineAt126 | 31, _ => fineAt127
  | q+32, h => absurd h (by omega)

end RealTables
