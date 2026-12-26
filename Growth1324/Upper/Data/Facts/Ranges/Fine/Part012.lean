import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 12288 to 13311 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt384 : fineSpan 384 = true := by decide +kernel
theorem fineAt385 : fineSpan 385 = true := by decide +kernel
theorem fineAt386 : fineSpan 386 = true := by decide +kernel
theorem fineAt387 : fineSpan 387 = true := by decide +kernel
theorem fineAt388 : fineSpan 388 = true := by decide +kernel
theorem fineAt389 : fineSpan 389 = true := by decide +kernel
theorem fineAt390 : fineSpan 390 = true := by decide +kernel
theorem fineAt391 : fineSpan 391 = true := by decide +kernel
theorem fineAt392 : fineSpan 392 = true := by decide +kernel
theorem fineAt393 : fineSpan 393 = true := by decide +kernel
theorem fineAt394 : fineSpan 394 = true := by decide +kernel
theorem fineAt395 : fineSpan 395 = true := by decide +kernel
theorem fineAt396 : fineSpan 396 = true := by decide +kernel
theorem fineAt397 : fineSpan 397 = true := by decide +kernel
theorem fineAt398 : fineSpan 398 = true := by decide +kernel
theorem fineAt399 : fineSpan 399 = true := by decide +kernel
theorem fineAt400 : fineSpan 400 = true := by decide +kernel
theorem fineAt401 : fineSpan 401 = true := by decide +kernel
theorem fineAt402 : fineSpan 402 = true := by decide +kernel
theorem fineAt403 : fineSpan 403 = true := by decide +kernel
theorem fineAt404 : fineSpan 404 = true := by decide +kernel
theorem fineAt405 : fineSpan 405 = true := by decide +kernel
theorem fineAt406 : fineSpan 406 = true := by decide +kernel
theorem fineAt407 : fineSpan 407 = true := by decide +kernel
theorem fineAt408 : fineSpan 408 = true := by decide +kernel
theorem fineAt409 : fineSpan 409 = true := by decide +kernel
theorem fineAt410 : fineSpan 410 = true := by decide +kernel
theorem fineAt411 : fineSpan 411 = true := by decide +kernel
theorem fineAt412 : fineSpan 412 = true := by decide +kernel
theorem fineAt413 : fineSpan 413 = true := by decide +kernel
theorem fineAt414 : fineSpan 414 = true := by decide +kernel
theorem fineAt415 : fineSpan 415 = true := by decide +kernel

theorem fine_12 : ∀ q, q < 32 → fineSpan (384+q) = true
  | 0, _ => fineAt384 | 1, _ => fineAt385 | 2, _ => fineAt386
  | 3, _ => fineAt387 | 4, _ => fineAt388 | 5, _ => fineAt389
  | 6, _ => fineAt390 | 7, _ => fineAt391 | 8, _ => fineAt392
  | 9, _ => fineAt393 | 10, _ => fineAt394 | 11, _ => fineAt395
  | 12, _ => fineAt396 | 13, _ => fineAt397 | 14, _ => fineAt398
  | 15, _ => fineAt399 | 16, _ => fineAt400 | 17, _ => fineAt401
  | 18, _ => fineAt402 | 19, _ => fineAt403 | 20, _ => fineAt404
  | 21, _ => fineAt405 | 22, _ => fineAt406 | 23, _ => fineAt407
  | 24, _ => fineAt408 | 25, _ => fineAt409 | 26, _ => fineAt410
  | 27, _ => fineAt411 | 28, _ => fineAt412 | 29, _ => fineAt413
  | 30, _ => fineAt414 | 31, _ => fineAt415
  | q+32, h => absurd h (by omega)

end RealTables
