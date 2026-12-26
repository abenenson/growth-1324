import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 5120 to 6143 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt160 : coarseSpan 160 = true := by decide +kernel
theorem coarseAt161 : coarseSpan 161 = true := by decide +kernel
theorem coarseAt162 : coarseSpan 162 = true := by decide +kernel
theorem coarseAt163 : coarseSpan 163 = true := by decide +kernel
theorem coarseAt164 : coarseSpan 164 = true := by decide +kernel
theorem coarseAt165 : coarseSpan 165 = true := by decide +kernel
theorem coarseAt166 : coarseSpan 166 = true := by decide +kernel
theorem coarseAt167 : coarseSpan 167 = true := by decide +kernel
theorem coarseAt168 : coarseSpan 168 = true := by decide +kernel
theorem coarseAt169 : coarseSpan 169 = true := by decide +kernel
theorem coarseAt170 : coarseSpan 170 = true := by decide +kernel
theorem coarseAt171 : coarseSpan 171 = true := by decide +kernel
theorem coarseAt172 : coarseSpan 172 = true := by decide +kernel
theorem coarseAt173 : coarseSpan 173 = true := by decide +kernel
theorem coarseAt174 : coarseSpan 174 = true := by decide +kernel
theorem coarseAt175 : coarseSpan 175 = true := by decide +kernel
theorem coarseAt176 : coarseSpan 176 = true := by decide +kernel
theorem coarseAt177 : coarseSpan 177 = true := by decide +kernel
theorem coarseAt178 : coarseSpan 178 = true := by decide +kernel
theorem coarseAt179 : coarseSpan 179 = true := by decide +kernel
theorem coarseAt180 : coarseSpan 180 = true := by decide +kernel
theorem coarseAt181 : coarseSpan 181 = true := by decide +kernel
theorem coarseAt182 : coarseSpan 182 = true := by decide +kernel
theorem coarseAt183 : coarseSpan 183 = true := by decide +kernel
theorem coarseAt184 : coarseSpan 184 = true := by decide +kernel
theorem coarseAt185 : coarseSpan 185 = true := by decide +kernel
theorem coarseAt186 : coarseSpan 186 = true := by decide +kernel
theorem coarseAt187 : coarseSpan 187 = true := by decide +kernel
theorem coarseAt188 : coarseSpan 188 = true := by decide +kernel
theorem coarseAt189 : coarseSpan 189 = true := by decide +kernel
theorem coarseAt190 : coarseSpan 190 = true := by decide +kernel
theorem coarseAt191 : coarseSpan 191 = true := by decide +kernel

theorem coarse_05 : ∀ q, q < 32 → coarseSpan (160+q) = true
  | 0, _ => coarseAt160 | 1, _ => coarseAt161 | 2, _ => coarseAt162
  | 3, _ => coarseAt163 | 4, _ => coarseAt164 | 5, _ => coarseAt165
  | 6, _ => coarseAt166 | 7, _ => coarseAt167 | 8, _ => coarseAt168
  | 9, _ => coarseAt169 | 10, _ => coarseAt170 | 11, _ => coarseAt171
  | 12, _ => coarseAt172 | 13, _ => coarseAt173 | 14, _ => coarseAt174
  | 15, _ => coarseAt175 | 16, _ => coarseAt176 | 17, _ => coarseAt177
  | 18, _ => coarseAt178 | 19, _ => coarseAt179 | 20, _ => coarseAt180
  | 21, _ => coarseAt181 | 22, _ => coarseAt182 | 23, _ => coarseAt183
  | 24, _ => coarseAt184 | 25, _ => coarseAt185 | 26, _ => coarseAt186
  | 27, _ => coarseAt187 | 28, _ => coarseAt188 | 29, _ => coarseAt189
  | 30, _ => coarseAt190 | 31, _ => coarseAt191
  | q+32, h => absurd h (by omega)

end RealTables
