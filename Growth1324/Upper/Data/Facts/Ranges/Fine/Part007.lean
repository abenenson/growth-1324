import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 7168 to 8191 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt224 : fineSpan 224 = true := by decide +kernel
theorem fineAt225 : fineSpan 225 = true := by decide +kernel
theorem fineAt226 : fineSpan 226 = true := by decide +kernel
theorem fineAt227 : fineSpan 227 = true := by decide +kernel
theorem fineAt228 : fineSpan 228 = true := by decide +kernel
theorem fineAt229 : fineSpan 229 = true := by decide +kernel
theorem fineAt230 : fineSpan 230 = true := by decide +kernel
theorem fineAt231 : fineSpan 231 = true := by decide +kernel
theorem fineAt232 : fineSpan 232 = true := by decide +kernel
theorem fineAt233 : fineSpan 233 = true := by decide +kernel
theorem fineAt234 : fineSpan 234 = true := by decide +kernel
theorem fineAt235 : fineSpan 235 = true := by decide +kernel
theorem fineAt236 : fineSpan 236 = true := by decide +kernel
theorem fineAt237 : fineSpan 237 = true := by decide +kernel
theorem fineAt238 : fineSpan 238 = true := by decide +kernel
theorem fineAt239 : fineSpan 239 = true := by decide +kernel
theorem fineAt240 : fineSpan 240 = true := by decide +kernel
theorem fineAt241 : fineSpan 241 = true := by decide +kernel
theorem fineAt242 : fineSpan 242 = true := by decide +kernel
theorem fineAt243 : fineSpan 243 = true := by decide +kernel
theorem fineAt244 : fineSpan 244 = true := by decide +kernel
theorem fineAt245 : fineSpan 245 = true := by decide +kernel
theorem fineAt246 : fineSpan 246 = true := by decide +kernel
theorem fineAt247 : fineSpan 247 = true := by decide +kernel
theorem fineAt248 : fineSpan 248 = true := by decide +kernel
theorem fineAt249 : fineSpan 249 = true := by decide +kernel
theorem fineAt250 : fineSpan 250 = true := by decide +kernel
theorem fineAt251 : fineSpan 251 = true := by decide +kernel
theorem fineAt252 : fineSpan 252 = true := by decide +kernel
theorem fineAt253 : fineSpan 253 = true := by decide +kernel
theorem fineAt254 : fineSpan 254 = true := by decide +kernel
theorem fineAt255 : fineSpan 255 = true := by decide +kernel

theorem fine_07 : ∀ q, q < 32 → fineSpan (224+q) = true
  | 0, _ => fineAt224 | 1, _ => fineAt225 | 2, _ => fineAt226
  | 3, _ => fineAt227 | 4, _ => fineAt228 | 5, _ => fineAt229
  | 6, _ => fineAt230 | 7, _ => fineAt231 | 8, _ => fineAt232
  | 9, _ => fineAt233 | 10, _ => fineAt234 | 11, _ => fineAt235
  | 12, _ => fineAt236 | 13, _ => fineAt237 | 14, _ => fineAt238
  | 15, _ => fineAt239 | 16, _ => fineAt240 | 17, _ => fineAt241
  | 18, _ => fineAt242 | 19, _ => fineAt243 | 20, _ => fineAt244
  | 21, _ => fineAt245 | 22, _ => fineAt246 | 23, _ => fineAt247
  | 24, _ => fineAt248 | 25, _ => fineAt249 | 26, _ => fineAt250
  | 27, _ => fineAt251 | 28, _ => fineAt252 | 29, _ => fineAt253
  | 30, _ => fineAt254 | 31, _ => fineAt255
  | q+32, h => absurd h (by omega)

end RealTables
