import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 9216 to 10239 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt288 : fineSpan 288 = true := by decide +kernel
theorem fineAt289 : fineSpan 289 = true := by decide +kernel
theorem fineAt290 : fineSpan 290 = true := by decide +kernel
theorem fineAt291 : fineSpan 291 = true := by decide +kernel
theorem fineAt292 : fineSpan 292 = true := by decide +kernel
theorem fineAt293 : fineSpan 293 = true := by decide +kernel
theorem fineAt294 : fineSpan 294 = true := by decide +kernel
theorem fineAt295 : fineSpan 295 = true := by decide +kernel
theorem fineAt296 : fineSpan 296 = true := by decide +kernel
theorem fineAt297 : fineSpan 297 = true := by decide +kernel
theorem fineAt298 : fineSpan 298 = true := by decide +kernel
theorem fineAt299 : fineSpan 299 = true := by decide +kernel
theorem fineAt300 : fineSpan 300 = true := by decide +kernel
theorem fineAt301 : fineSpan 301 = true := by decide +kernel
theorem fineAt302 : fineSpan 302 = true := by decide +kernel
theorem fineAt303 : fineSpan 303 = true := by decide +kernel
theorem fineAt304 : fineSpan 304 = true := by decide +kernel
theorem fineAt305 : fineSpan 305 = true := by decide +kernel
theorem fineAt306 : fineSpan 306 = true := by decide +kernel
theorem fineAt307 : fineSpan 307 = true := by decide +kernel
theorem fineAt308 : fineSpan 308 = true := by decide +kernel
theorem fineAt309 : fineSpan 309 = true := by decide +kernel
theorem fineAt310 : fineSpan 310 = true := by decide +kernel
theorem fineAt311 : fineSpan 311 = true := by decide +kernel
theorem fineAt312 : fineSpan 312 = true := by decide +kernel
theorem fineAt313 : fineSpan 313 = true := by decide +kernel
theorem fineAt314 : fineSpan 314 = true := by decide +kernel
theorem fineAt315 : fineSpan 315 = true := by decide +kernel
theorem fineAt316 : fineSpan 316 = true := by decide +kernel
theorem fineAt317 : fineSpan 317 = true := by decide +kernel
theorem fineAt318 : fineSpan 318 = true := by decide +kernel
theorem fineAt319 : fineSpan 319 = true := by decide +kernel

theorem fine_09 : ∀ q, q < 32 → fineSpan (288+q) = true
  | 0, _ => fineAt288 | 1, _ => fineAt289 | 2, _ => fineAt290
  | 3, _ => fineAt291 | 4, _ => fineAt292 | 5, _ => fineAt293
  | 6, _ => fineAt294 | 7, _ => fineAt295 | 8, _ => fineAt296
  | 9, _ => fineAt297 | 10, _ => fineAt298 | 11, _ => fineAt299
  | 12, _ => fineAt300 | 13, _ => fineAt301 | 14, _ => fineAt302
  | 15, _ => fineAt303 | 16, _ => fineAt304 | 17, _ => fineAt305
  | 18, _ => fineAt306 | 19, _ => fineAt307 | 20, _ => fineAt308
  | 21, _ => fineAt309 | 22, _ => fineAt310 | 23, _ => fineAt311
  | 24, _ => fineAt312 | 25, _ => fineAt313 | 26, _ => fineAt314
  | 27, _ => fineAt315 | 28, _ => fineAt316 | 29, _ => fineAt317
  | 30, _ => fineAt318 | 31, _ => fineAt319
  | q+32, h => absurd h (by omega)

end RealTables
