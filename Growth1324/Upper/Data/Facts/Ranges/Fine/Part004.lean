import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 4096 to 5119 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt128 : fineSpan 128 = true := by decide +kernel
theorem fineAt129 : fineSpan 129 = true := by decide +kernel
theorem fineAt130 : fineSpan 130 = true := by decide +kernel
theorem fineAt131 : fineSpan 131 = true := by decide +kernel
theorem fineAt132 : fineSpan 132 = true := by decide +kernel
theorem fineAt133 : fineSpan 133 = true := by decide +kernel
theorem fineAt134 : fineSpan 134 = true := by decide +kernel
theorem fineAt135 : fineSpan 135 = true := by decide +kernel
theorem fineAt136 : fineSpan 136 = true := by decide +kernel
theorem fineAt137 : fineSpan 137 = true := by decide +kernel
theorem fineAt138 : fineSpan 138 = true := by decide +kernel
theorem fineAt139 : fineSpan 139 = true := by decide +kernel
theorem fineAt140 : fineSpan 140 = true := by decide +kernel
theorem fineAt141 : fineSpan 141 = true := by decide +kernel
theorem fineAt142 : fineSpan 142 = true := by decide +kernel
theorem fineAt143 : fineSpan 143 = true := by decide +kernel
theorem fineAt144 : fineSpan 144 = true := by decide +kernel
theorem fineAt145 : fineSpan 145 = true := by decide +kernel
theorem fineAt146 : fineSpan 146 = true := by decide +kernel
theorem fineAt147 : fineSpan 147 = true := by decide +kernel
theorem fineAt148 : fineSpan 148 = true := by decide +kernel
theorem fineAt149 : fineSpan 149 = true := by decide +kernel
theorem fineAt150 : fineSpan 150 = true := by decide +kernel
theorem fineAt151 : fineSpan 151 = true := by decide +kernel
theorem fineAt152 : fineSpan 152 = true := by decide +kernel
theorem fineAt153 : fineSpan 153 = true := by decide +kernel
theorem fineAt154 : fineSpan 154 = true := by decide +kernel
theorem fineAt155 : fineSpan 155 = true := by decide +kernel
theorem fineAt156 : fineSpan 156 = true := by decide +kernel
theorem fineAt157 : fineSpan 157 = true := by decide +kernel
theorem fineAt158 : fineSpan 158 = true := by decide +kernel
theorem fineAt159 : fineSpan 159 = true := by decide +kernel

theorem fine_04 : ∀ q, q < 32 → fineSpan (128+q) = true
  | 0, _ => fineAt128 | 1, _ => fineAt129 | 2, _ => fineAt130
  | 3, _ => fineAt131 | 4, _ => fineAt132 | 5, _ => fineAt133
  | 6, _ => fineAt134 | 7, _ => fineAt135 | 8, _ => fineAt136
  | 9, _ => fineAt137 | 10, _ => fineAt138 | 11, _ => fineAt139
  | 12, _ => fineAt140 | 13, _ => fineAt141 | 14, _ => fineAt142
  | 15, _ => fineAt143 | 16, _ => fineAt144 | 17, _ => fineAt145
  | 18, _ => fineAt146 | 19, _ => fineAt147 | 20, _ => fineAt148
  | 21, _ => fineAt149 | 22, _ => fineAt150 | 23, _ => fineAt151
  | 24, _ => fineAt152 | 25, _ => fineAt153 | 26, _ => fineAt154
  | 27, _ => fineAt155 | 28, _ => fineAt156 | 29, _ => fineAt157
  | 30, _ => fineAt158 | 31, _ => fineAt159
  | q+32, h => absurd h (by omega)

end RealTables
