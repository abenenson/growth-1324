import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 8192 to 9215 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt256 : fineSpan 256 = true := by decide +kernel
theorem fineAt257 : fineSpan 257 = true := by decide +kernel
theorem fineAt258 : fineSpan 258 = true := by decide +kernel
theorem fineAt259 : fineSpan 259 = true := by decide +kernel
theorem fineAt260 : fineSpan 260 = true := by decide +kernel
theorem fineAt261 : fineSpan 261 = true := by decide +kernel
theorem fineAt262 : fineSpan 262 = true := by decide +kernel
theorem fineAt263 : fineSpan 263 = true := by decide +kernel
theorem fineAt264 : fineSpan 264 = true := by decide +kernel
theorem fineAt265 : fineSpan 265 = true := by decide +kernel
theorem fineAt266 : fineSpan 266 = true := by decide +kernel
theorem fineAt267 : fineSpan 267 = true := by decide +kernel
theorem fineAt268 : fineSpan 268 = true := by decide +kernel
theorem fineAt269 : fineSpan 269 = true := by decide +kernel
theorem fineAt270 : fineSpan 270 = true := by decide +kernel
theorem fineAt271 : fineSpan 271 = true := by decide +kernel
theorem fineAt272 : fineSpan 272 = true := by decide +kernel
theorem fineAt273 : fineSpan 273 = true := by decide +kernel
theorem fineAt274 : fineSpan 274 = true := by decide +kernel
theorem fineAt275 : fineSpan 275 = true := by decide +kernel
theorem fineAt276 : fineSpan 276 = true := by decide +kernel
theorem fineAt277 : fineSpan 277 = true := by decide +kernel
theorem fineAt278 : fineSpan 278 = true := by decide +kernel
theorem fineAt279 : fineSpan 279 = true := by decide +kernel
theorem fineAt280 : fineSpan 280 = true := by decide +kernel
theorem fineAt281 : fineSpan 281 = true := by decide +kernel
theorem fineAt282 : fineSpan 282 = true := by decide +kernel
theorem fineAt283 : fineSpan 283 = true := by decide +kernel
theorem fineAt284 : fineSpan 284 = true := by decide +kernel
theorem fineAt285 : fineSpan 285 = true := by decide +kernel
theorem fineAt286 : fineSpan 286 = true := by decide +kernel
theorem fineAt287 : fineSpan 287 = true := by decide +kernel

theorem fine_08 : ∀ q, q < 32 → fineSpan (256+q) = true
  | 0, _ => fineAt256 | 1, _ => fineAt257 | 2, _ => fineAt258
  | 3, _ => fineAt259 | 4, _ => fineAt260 | 5, _ => fineAt261
  | 6, _ => fineAt262 | 7, _ => fineAt263 | 8, _ => fineAt264
  | 9, _ => fineAt265 | 10, _ => fineAt266 | 11, _ => fineAt267
  | 12, _ => fineAt268 | 13, _ => fineAt269 | 14, _ => fineAt270
  | 15, _ => fineAt271 | 16, _ => fineAt272 | 17, _ => fineAt273
  | 18, _ => fineAt274 | 19, _ => fineAt275 | 20, _ => fineAt276
  | 21, _ => fineAt277 | 22, _ => fineAt278 | 23, _ => fineAt279
  | 24, _ => fineAt280 | 25, _ => fineAt281 | 26, _ => fineAt282
  | 27, _ => fineAt283 | 28, _ => fineAt284 | 29, _ => fineAt285
  | 30, _ => fineAt286 | 31, _ => fineAt287
  | q+32, h => absurd h (by omega)

end RealTables
