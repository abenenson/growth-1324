import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 7168 to 8191 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt224 : coarseSpan 224 = true := by decide +kernel
theorem coarseAt225 : coarseSpan 225 = true := by decide +kernel
theorem coarseAt226 : coarseSpan 226 = true := by decide +kernel
theorem coarseAt227 : coarseSpan 227 = true := by decide +kernel
theorem coarseAt228 : coarseSpan 228 = true := by decide +kernel
theorem coarseAt229 : coarseSpan 229 = true := by decide +kernel
theorem coarseAt230 : coarseSpan 230 = true := by decide +kernel
theorem coarseAt231 : coarseSpan 231 = true := by decide +kernel
theorem coarseAt232 : coarseSpan 232 = true := by decide +kernel
theorem coarseAt233 : coarseSpan 233 = true := by decide +kernel
theorem coarseAt234 : coarseSpan 234 = true := by decide +kernel
theorem coarseAt235 : coarseSpan 235 = true := by decide +kernel
theorem coarseAt236 : coarseSpan 236 = true := by decide +kernel
theorem coarseAt237 : coarseSpan 237 = true := by decide +kernel
theorem coarseAt238 : coarseSpan 238 = true := by decide +kernel
theorem coarseAt239 : coarseSpan 239 = true := by decide +kernel
theorem coarseAt240 : coarseSpan 240 = true := by decide +kernel
theorem coarseAt241 : coarseSpan 241 = true := by decide +kernel
theorem coarseAt242 : coarseSpan 242 = true := by decide +kernel
theorem coarseAt243 : coarseSpan 243 = true := by decide +kernel
theorem coarseAt244 : coarseSpan 244 = true := by decide +kernel
theorem coarseAt245 : coarseSpan 245 = true := by decide +kernel
theorem coarseAt246 : coarseSpan 246 = true := by decide +kernel
theorem coarseAt247 : coarseSpan 247 = true := by decide +kernel
theorem coarseAt248 : coarseSpan 248 = true := by decide +kernel
theorem coarseAt249 : coarseSpan 249 = true := by decide +kernel
theorem coarseAt250 : coarseSpan 250 = true := by decide +kernel
theorem coarseAt251 : coarseSpan 251 = true := by decide +kernel
theorem coarseAt252 : coarseSpan 252 = true := by decide +kernel
theorem coarseAt253 : coarseSpan 253 = true := by decide +kernel
theorem coarseAt254 : coarseSpan 254 = true := by decide +kernel
theorem coarseAt255 : coarseSpan 255 = true := by decide +kernel

theorem coarse_07 : ∀ q, q < 32 → coarseSpan (224+q) = true
  | 0, _ => coarseAt224 | 1, _ => coarseAt225 | 2, _ => coarseAt226
  | 3, _ => coarseAt227 | 4, _ => coarseAt228 | 5, _ => coarseAt229
  | 6, _ => coarseAt230 | 7, _ => coarseAt231 | 8, _ => coarseAt232
  | 9, _ => coarseAt233 | 10, _ => coarseAt234 | 11, _ => coarseAt235
  | 12, _ => coarseAt236 | 13, _ => coarseAt237 | 14, _ => coarseAt238
  | 15, _ => coarseAt239 | 16, _ => coarseAt240 | 17, _ => coarseAt241
  | 18, _ => coarseAt242 | 19, _ => coarseAt243 | 20, _ => coarseAt244
  | 21, _ => coarseAt245 | 22, _ => coarseAt246 | 23, _ => coarseAt247
  | 24, _ => coarseAt248 | 25, _ => coarseAt249 | 26, _ => coarseAt250
  | 27, _ => coarseAt251 | 28, _ => coarseAt252 | 29, _ => coarseAt253
  | 30, _ => coarseAt254 | 31, _ => coarseAt255
  | q+32, h => absurd h (by omega)

end RealTables
