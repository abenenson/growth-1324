import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 5120 to 6143 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt160 : fineSpan 160 = true := by decide +kernel
theorem fineAt161 : fineSpan 161 = true := by decide +kernel
theorem fineAt162 : fineSpan 162 = true := by decide +kernel
theorem fineAt163 : fineSpan 163 = true := by decide +kernel
theorem fineAt164 : fineSpan 164 = true := by decide +kernel
theorem fineAt165 : fineSpan 165 = true := by decide +kernel
theorem fineAt166 : fineSpan 166 = true := by decide +kernel
theorem fineAt167 : fineSpan 167 = true := by decide +kernel
theorem fineAt168 : fineSpan 168 = true := by decide +kernel
theorem fineAt169 : fineSpan 169 = true := by decide +kernel
theorem fineAt170 : fineSpan 170 = true := by decide +kernel
theorem fineAt171 : fineSpan 171 = true := by decide +kernel
theorem fineAt172 : fineSpan 172 = true := by decide +kernel
theorem fineAt173 : fineSpan 173 = true := by decide +kernel
theorem fineAt174 : fineSpan 174 = true := by decide +kernel
theorem fineAt175 : fineSpan 175 = true := by decide +kernel
theorem fineAt176 : fineSpan 176 = true := by decide +kernel
theorem fineAt177 : fineSpan 177 = true := by decide +kernel
theorem fineAt178 : fineSpan 178 = true := by decide +kernel
theorem fineAt179 : fineSpan 179 = true := by decide +kernel
theorem fineAt180 : fineSpan 180 = true := by decide +kernel
theorem fineAt181 : fineSpan 181 = true := by decide +kernel
theorem fineAt182 : fineSpan 182 = true := by decide +kernel
theorem fineAt183 : fineSpan 183 = true := by decide +kernel
theorem fineAt184 : fineSpan 184 = true := by decide +kernel
theorem fineAt185 : fineSpan 185 = true := by decide +kernel
theorem fineAt186 : fineSpan 186 = true := by decide +kernel
theorem fineAt187 : fineSpan 187 = true := by decide +kernel
theorem fineAt188 : fineSpan 188 = true := by decide +kernel
theorem fineAt189 : fineSpan 189 = true := by decide +kernel
theorem fineAt190 : fineSpan 190 = true := by decide +kernel
theorem fineAt191 : fineSpan 191 = true := by decide +kernel

theorem fine_05 : ∀ q, q < 32 → fineSpan (160+q) = true
  | 0, _ => fineAt160 | 1, _ => fineAt161 | 2, _ => fineAt162
  | 3, _ => fineAt163 | 4, _ => fineAt164 | 5, _ => fineAt165
  | 6, _ => fineAt166 | 7, _ => fineAt167 | 8, _ => fineAt168
  | 9, _ => fineAt169 | 10, _ => fineAt170 | 11, _ => fineAt171
  | 12, _ => fineAt172 | 13, _ => fineAt173 | 14, _ => fineAt174
  | 15, _ => fineAt175 | 16, _ => fineAt176 | 17, _ => fineAt177
  | 18, _ => fineAt178 | 19, _ => fineAt179 | 20, _ => fineAt180
  | 21, _ => fineAt181 | 22, _ => fineAt182 | 23, _ => fineAt183
  | 24, _ => fineAt184 | 25, _ => fineAt185 | 26, _ => fineAt186
  | 27, _ => fineAt187 | 28, _ => fineAt188 | 29, _ => fineAt189
  | 30, _ => fineAt190 | 31, _ => fineAt191
  | q+32, h => absurd h (by omega)

end RealTables
