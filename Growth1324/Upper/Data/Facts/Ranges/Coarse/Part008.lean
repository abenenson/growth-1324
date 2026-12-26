import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 8192 to 9215 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt256 : coarseSpan 256 = true := by decide +kernel
theorem coarseAt257 : coarseSpan 257 = true := by decide +kernel
theorem coarseAt258 : coarseSpan 258 = true := by decide +kernel
theorem coarseAt259 : coarseSpan 259 = true := by decide +kernel
theorem coarseAt260 : coarseSpan 260 = true := by decide +kernel
theorem coarseAt261 : coarseSpan 261 = true := by decide +kernel
theorem coarseAt262 : coarseSpan 262 = true := by decide +kernel
theorem coarseAt263 : coarseSpan 263 = true := by decide +kernel
theorem coarseAt264 : coarseSpan 264 = true := by decide +kernel
theorem coarseAt265 : coarseSpan 265 = true := by decide +kernel
theorem coarseAt266 : coarseSpan 266 = true := by decide +kernel
theorem coarseAt267 : coarseSpan 267 = true := by decide +kernel
theorem coarseAt268 : coarseSpan 268 = true := by decide +kernel
theorem coarseAt269 : coarseSpan 269 = true := by decide +kernel
theorem coarseAt270 : coarseSpan 270 = true := by decide +kernel
theorem coarseAt271 : coarseSpan 271 = true := by decide +kernel
theorem coarseAt272 : coarseSpan 272 = true := by decide +kernel
theorem coarseAt273 : coarseSpan 273 = true := by decide +kernel
theorem coarseAt274 : coarseSpan 274 = true := by decide +kernel
theorem coarseAt275 : coarseSpan 275 = true := by decide +kernel
theorem coarseAt276 : coarseSpan 276 = true := by decide +kernel
theorem coarseAt277 : coarseSpan 277 = true := by decide +kernel
theorem coarseAt278 : coarseSpan 278 = true := by decide +kernel
theorem coarseAt279 : coarseSpan 279 = true := by decide +kernel
theorem coarseAt280 : coarseSpan 280 = true := by decide +kernel
theorem coarseAt281 : coarseSpan 281 = true := by decide +kernel
theorem coarseAt282 : coarseSpan 282 = true := by decide +kernel
theorem coarseAt283 : coarseSpan 283 = true := by decide +kernel
theorem coarseAt284 : coarseSpan 284 = true := by decide +kernel
theorem coarseAt285 : coarseSpan 285 = true := by decide +kernel
theorem coarseAt286 : coarseSpan 286 = true := by decide +kernel
theorem coarseAt287 : coarseSpan 287 = true := by decide +kernel

theorem coarse_08 : ∀ q, q < 32 → coarseSpan (256+q) = true
  | 0, _ => coarseAt256 | 1, _ => coarseAt257 | 2, _ => coarseAt258
  | 3, _ => coarseAt259 | 4, _ => coarseAt260 | 5, _ => coarseAt261
  | 6, _ => coarseAt262 | 7, _ => coarseAt263 | 8, _ => coarseAt264
  | 9, _ => coarseAt265 | 10, _ => coarseAt266 | 11, _ => coarseAt267
  | 12, _ => coarseAt268 | 13, _ => coarseAt269 | 14, _ => coarseAt270
  | 15, _ => coarseAt271 | 16, _ => coarseAt272 | 17, _ => coarseAt273
  | 18, _ => coarseAt274 | 19, _ => coarseAt275 | 20, _ => coarseAt276
  | 21, _ => coarseAt277 | 22, _ => coarseAt278 | 23, _ => coarseAt279
  | 24, _ => coarseAt280 | 25, _ => coarseAt281 | 26, _ => coarseAt282
  | 27, _ => coarseAt283 | 28, _ => coarseAt284 | 29, _ => coarseAt285
  | 30, _ => coarseAt286 | 31, _ => coarseAt287
  | q+32, h => absurd h (by omega)

end RealTables
