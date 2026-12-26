import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 4096 to 5119 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt128 : coarseSpan 128 = true := by decide +kernel
theorem coarseAt129 : coarseSpan 129 = true := by decide +kernel
theorem coarseAt130 : coarseSpan 130 = true := by decide +kernel
theorem coarseAt131 : coarseSpan 131 = true := by decide +kernel
theorem coarseAt132 : coarseSpan 132 = true := by decide +kernel
theorem coarseAt133 : coarseSpan 133 = true := by decide +kernel
theorem coarseAt134 : coarseSpan 134 = true := by decide +kernel
theorem coarseAt135 : coarseSpan 135 = true := by decide +kernel
theorem coarseAt136 : coarseSpan 136 = true := by decide +kernel
theorem coarseAt137 : coarseSpan 137 = true := by decide +kernel
theorem coarseAt138 : coarseSpan 138 = true := by decide +kernel
theorem coarseAt139 : coarseSpan 139 = true := by decide +kernel
theorem coarseAt140 : coarseSpan 140 = true := by decide +kernel
theorem coarseAt141 : coarseSpan 141 = true := by decide +kernel
theorem coarseAt142 : coarseSpan 142 = true := by decide +kernel
theorem coarseAt143 : coarseSpan 143 = true := by decide +kernel
theorem coarseAt144 : coarseSpan 144 = true := by decide +kernel
theorem coarseAt145 : coarseSpan 145 = true := by decide +kernel
theorem coarseAt146 : coarseSpan 146 = true := by decide +kernel
theorem coarseAt147 : coarseSpan 147 = true := by decide +kernel
theorem coarseAt148 : coarseSpan 148 = true := by decide +kernel
theorem coarseAt149 : coarseSpan 149 = true := by decide +kernel
theorem coarseAt150 : coarseSpan 150 = true := by decide +kernel
theorem coarseAt151 : coarseSpan 151 = true := by decide +kernel
theorem coarseAt152 : coarseSpan 152 = true := by decide +kernel
theorem coarseAt153 : coarseSpan 153 = true := by decide +kernel
theorem coarseAt154 : coarseSpan 154 = true := by decide +kernel
theorem coarseAt155 : coarseSpan 155 = true := by decide +kernel
theorem coarseAt156 : coarseSpan 156 = true := by decide +kernel
theorem coarseAt157 : coarseSpan 157 = true := by decide +kernel
theorem coarseAt158 : coarseSpan 158 = true := by decide +kernel
theorem coarseAt159 : coarseSpan 159 = true := by decide +kernel

theorem coarse_04 : ∀ q, q < 32 → coarseSpan (128+q) = true
  | 0, _ => coarseAt128 | 1, _ => coarseAt129 | 2, _ => coarseAt130
  | 3, _ => coarseAt131 | 4, _ => coarseAt132 | 5, _ => coarseAt133
  | 6, _ => coarseAt134 | 7, _ => coarseAt135 | 8, _ => coarseAt136
  | 9, _ => coarseAt137 | 10, _ => coarseAt138 | 11, _ => coarseAt139
  | 12, _ => coarseAt140 | 13, _ => coarseAt141 | 14, _ => coarseAt142
  | 15, _ => coarseAt143 | 16, _ => coarseAt144 | 17, _ => coarseAt145
  | 18, _ => coarseAt146 | 19, _ => coarseAt147 | 20, _ => coarseAt148
  | 21, _ => coarseAt149 | 22, _ => coarseAt150 | 23, _ => coarseAt151
  | 24, _ => coarseAt152 | 25, _ => coarseAt153 | 26, _ => coarseAt154
  | 27, _ => coarseAt155 | 28, _ => coarseAt156 | 29, _ => coarseAt157
  | 30, _ => coarseAt158 | 31, _ => coarseAt159
  | q+32, h => absurd h (by omega)

end RealTables
