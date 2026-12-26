import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 6144 to 7167 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt192 : fineSpan 192 = true := by decide +kernel
theorem fineAt193 : fineSpan 193 = true := by decide +kernel
theorem fineAt194 : fineSpan 194 = true := by decide +kernel
theorem fineAt195 : fineSpan 195 = true := by decide +kernel
theorem fineAt196 : fineSpan 196 = true := by decide +kernel
theorem fineAt197 : fineSpan 197 = true := by decide +kernel
theorem fineAt198 : fineSpan 198 = true := by decide +kernel
theorem fineAt199 : fineSpan 199 = true := by decide +kernel
theorem fineAt200 : fineSpan 200 = true := by decide +kernel
theorem fineAt201 : fineSpan 201 = true := by decide +kernel
theorem fineAt202 : fineSpan 202 = true := by decide +kernel
theorem fineAt203 : fineSpan 203 = true := by decide +kernel
theorem fineAt204 : fineSpan 204 = true := by decide +kernel
theorem fineAt205 : fineSpan 205 = true := by decide +kernel
theorem fineAt206 : fineSpan 206 = true := by decide +kernel
theorem fineAt207 : fineSpan 207 = true := by decide +kernel
theorem fineAt208 : fineSpan 208 = true := by decide +kernel
theorem fineAt209 : fineSpan 209 = true := by decide +kernel
theorem fineAt210 : fineSpan 210 = true := by decide +kernel
theorem fineAt211 : fineSpan 211 = true := by decide +kernel
theorem fineAt212 : fineSpan 212 = true := by decide +kernel
theorem fineAt213 : fineSpan 213 = true := by decide +kernel
theorem fineAt214 : fineSpan 214 = true := by decide +kernel
theorem fineAt215 : fineSpan 215 = true := by decide +kernel
theorem fineAt216 : fineSpan 216 = true := by decide +kernel
theorem fineAt217 : fineSpan 217 = true := by decide +kernel
theorem fineAt218 : fineSpan 218 = true := by decide +kernel
theorem fineAt219 : fineSpan 219 = true := by decide +kernel
theorem fineAt220 : fineSpan 220 = true := by decide +kernel
theorem fineAt221 : fineSpan 221 = true := by decide +kernel
theorem fineAt222 : fineSpan 222 = true := by decide +kernel
theorem fineAt223 : fineSpan 223 = true := by decide +kernel

theorem fine_06 : ∀ q, q < 32 → fineSpan (192+q) = true
  | 0, _ => fineAt192 | 1, _ => fineAt193 | 2, _ => fineAt194
  | 3, _ => fineAt195 | 4, _ => fineAt196 | 5, _ => fineAt197
  | 6, _ => fineAt198 | 7, _ => fineAt199 | 8, _ => fineAt200
  | 9, _ => fineAt201 | 10, _ => fineAt202 | 11, _ => fineAt203
  | 12, _ => fineAt204 | 13, _ => fineAt205 | 14, _ => fineAt206
  | 15, _ => fineAt207 | 16, _ => fineAt208 | 17, _ => fineAt209
  | 18, _ => fineAt210 | 19, _ => fineAt211 | 20, _ => fineAt212
  | 21, _ => fineAt213 | 22, _ => fineAt214 | 23, _ => fineAt215
  | 24, _ => fineAt216 | 25, _ => fineAt217 | 26, _ => fineAt218
  | 27, _ => fineAt219 | 28, _ => fineAt220 | 29, _ => fineAt221
  | 30, _ => fineAt222 | 31, _ => fineAt223
  | q+32, h => absurd h (by omega)

end RealTables
