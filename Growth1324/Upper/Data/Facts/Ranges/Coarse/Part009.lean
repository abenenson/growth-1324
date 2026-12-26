import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 9216 to 10239 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt288 : coarseSpan 288 = true := by decide +kernel
theorem coarseAt289 : coarseSpan 289 = true := by decide +kernel
theorem coarseAt290 : coarseSpan 290 = true := by decide +kernel
theorem coarseAt291 : coarseSpan 291 = true := by decide +kernel
theorem coarseAt292 : coarseSpan 292 = true := by decide +kernel
theorem coarseAt293 : coarseSpan 293 = true := by decide +kernel
theorem coarseAt294 : coarseSpan 294 = true := by decide +kernel
theorem coarseAt295 : coarseSpan 295 = true := by decide +kernel
theorem coarseAt296 : coarseSpan 296 = true := by decide +kernel
theorem coarseAt297 : coarseSpan 297 = true := by decide +kernel
theorem coarseAt298 : coarseSpan 298 = true := by decide +kernel
theorem coarseAt299 : coarseSpan 299 = true := by decide +kernel
theorem coarseAt300 : coarseSpan 300 = true := by decide +kernel
theorem coarseAt301 : coarseSpan 301 = true := by decide +kernel
theorem coarseAt302 : coarseSpan 302 = true := by decide +kernel
theorem coarseAt303 : coarseSpan 303 = true := by decide +kernel
theorem coarseAt304 : coarseSpan 304 = true := by decide +kernel
theorem coarseAt305 : coarseSpan 305 = true := by decide +kernel
theorem coarseAt306 : coarseSpan 306 = true := by decide +kernel
theorem coarseAt307 : coarseSpan 307 = true := by decide +kernel
theorem coarseAt308 : coarseSpan 308 = true := by decide +kernel
theorem coarseAt309 : coarseSpan 309 = true := by decide +kernel
theorem coarseAt310 : coarseSpan 310 = true := by decide +kernel
theorem coarseAt311 : coarseSpan 311 = true := by decide +kernel
theorem coarseAt312 : coarseSpan 312 = true := by decide +kernel
theorem coarseAt313 : coarseSpan 313 = true := by decide +kernel
theorem coarseAt314 : coarseSpan 314 = true := by decide +kernel
theorem coarseAt315 : coarseSpan 315 = true := by decide +kernel
theorem coarseAt316 : coarseSpan 316 = true := by decide +kernel
theorem coarseAt317 : coarseSpan 317 = true := by decide +kernel
theorem coarseAt318 : coarseSpan 318 = true := by decide +kernel
theorem coarseAt319 : coarseSpan 319 = true := by decide +kernel

theorem coarse_09 : ∀ q, q < 32 → coarseSpan (288+q) = true
  | 0, _ => coarseAt288 | 1, _ => coarseAt289 | 2, _ => coarseAt290
  | 3, _ => coarseAt291 | 4, _ => coarseAt292 | 5, _ => coarseAt293
  | 6, _ => coarseAt294 | 7, _ => coarseAt295 | 8, _ => coarseAt296
  | 9, _ => coarseAt297 | 10, _ => coarseAt298 | 11, _ => coarseAt299
  | 12, _ => coarseAt300 | 13, _ => coarseAt301 | 14, _ => coarseAt302
  | 15, _ => coarseAt303 | 16, _ => coarseAt304 | 17, _ => coarseAt305
  | 18, _ => coarseAt306 | 19, _ => coarseAt307 | 20, _ => coarseAt308
  | 21, _ => coarseAt309 | 22, _ => coarseAt310 | 23, _ => coarseAt311
  | 24, _ => coarseAt312 | 25, _ => coarseAt313 | 26, _ => coarseAt314
  | 27, _ => coarseAt315 | 28, _ => coarseAt316 | 29, _ => coarseAt317
  | 30, _ => coarseAt318 | 31, _ => coarseAt319
  | q+32, h => absurd h (by omega)

end RealTables
