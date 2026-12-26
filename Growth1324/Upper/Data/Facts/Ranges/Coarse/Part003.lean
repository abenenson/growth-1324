import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 3072 to 4095 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt96 : coarseSpan 96 = true := by decide +kernel
theorem coarseAt97 : coarseSpan 97 = true := by decide +kernel
theorem coarseAt98 : coarseSpan 98 = true := by decide +kernel
theorem coarseAt99 : coarseSpan 99 = true := by decide +kernel
theorem coarseAt100 : coarseSpan 100 = true := by decide +kernel
theorem coarseAt101 : coarseSpan 101 = true := by decide +kernel
theorem coarseAt102 : coarseSpan 102 = true := by decide +kernel
theorem coarseAt103 : coarseSpan 103 = true := by decide +kernel
theorem coarseAt104 : coarseSpan 104 = true := by decide +kernel
theorem coarseAt105 : coarseSpan 105 = true := by decide +kernel
theorem coarseAt106 : coarseSpan 106 = true := by decide +kernel
theorem coarseAt107 : coarseSpan 107 = true := by decide +kernel
theorem coarseAt108 : coarseSpan 108 = true := by decide +kernel
theorem coarseAt109 : coarseSpan 109 = true := by decide +kernel
theorem coarseAt110 : coarseSpan 110 = true := by decide +kernel
theorem coarseAt111 : coarseSpan 111 = true := by decide +kernel
theorem coarseAt112 : coarseSpan 112 = true := by decide +kernel
theorem coarseAt113 : coarseSpan 113 = true := by decide +kernel
theorem coarseAt114 : coarseSpan 114 = true := by decide +kernel
theorem coarseAt115 : coarseSpan 115 = true := by decide +kernel
theorem coarseAt116 : coarseSpan 116 = true := by decide +kernel
theorem coarseAt117 : coarseSpan 117 = true := by decide +kernel
theorem coarseAt118 : coarseSpan 118 = true := by decide +kernel
theorem coarseAt119 : coarseSpan 119 = true := by decide +kernel
theorem coarseAt120 : coarseSpan 120 = true := by decide +kernel
theorem coarseAt121 : coarseSpan 121 = true := by decide +kernel
theorem coarseAt122 : coarseSpan 122 = true := by decide +kernel
theorem coarseAt123 : coarseSpan 123 = true := by decide +kernel
theorem coarseAt124 : coarseSpan 124 = true := by decide +kernel
theorem coarseAt125 : coarseSpan 125 = true := by decide +kernel
theorem coarseAt126 : coarseSpan 126 = true := by decide +kernel
theorem coarseAt127 : coarseSpan 127 = true := by decide +kernel

theorem coarse_03 : ∀ q, q < 32 → coarseSpan (96+q) = true
  | 0, _ => coarseAt96 | 1, _ => coarseAt97 | 2, _ => coarseAt98
  | 3, _ => coarseAt99 | 4, _ => coarseAt100 | 5, _ => coarseAt101
  | 6, _ => coarseAt102 | 7, _ => coarseAt103 | 8, _ => coarseAt104
  | 9, _ => coarseAt105 | 10, _ => coarseAt106 | 11, _ => coarseAt107
  | 12, _ => coarseAt108 | 13, _ => coarseAt109 | 14, _ => coarseAt110
  | 15, _ => coarseAt111 | 16, _ => coarseAt112 | 17, _ => coarseAt113
  | 18, _ => coarseAt114 | 19, _ => coarseAt115 | 20, _ => coarseAt116
  | 21, _ => coarseAt117 | 22, _ => coarseAt118 | 23, _ => coarseAt119
  | 24, _ => coarseAt120 | 25, _ => coarseAt121 | 26, _ => coarseAt122
  | 27, _ => coarseAt123 | 28, _ => coarseAt124 | 29, _ => coarseAt125
  | 30, _ => coarseAt126 | 31, _ => coarseAt127
  | q+32, h => absurd h (by omega)

end RealTables
