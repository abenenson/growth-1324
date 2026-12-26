import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 12288 to 13311 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt384 : coarseSpan 384 = true := by decide +kernel
theorem coarseAt385 : coarseSpan 385 = true := by decide +kernel
theorem coarseAt386 : coarseSpan 386 = true := by decide +kernel
theorem coarseAt387 : coarseSpan 387 = true := by decide +kernel
theorem coarseAt388 : coarseSpan 388 = true := by decide +kernel
theorem coarseAt389 : coarseSpan 389 = true := by decide +kernel
theorem coarseAt390 : coarseSpan 390 = true := by decide +kernel
theorem coarseAt391 : coarseSpan 391 = true := by decide +kernel
theorem coarseAt392 : coarseSpan 392 = true := by decide +kernel
theorem coarseAt393 : coarseSpan 393 = true := by decide +kernel
theorem coarseAt394 : coarseSpan 394 = true := by decide +kernel
theorem coarseAt395 : coarseSpan 395 = true := by decide +kernel
theorem coarseAt396 : coarseSpan 396 = true := by decide +kernel
theorem coarseAt397 : coarseSpan 397 = true := by decide +kernel
theorem coarseAt398 : coarseSpan 398 = true := by decide +kernel
theorem coarseAt399 : coarseSpan 399 = true := by decide +kernel
theorem coarseAt400 : coarseSpan 400 = true := by decide +kernel
theorem coarseAt401 : coarseSpan 401 = true := by decide +kernel
theorem coarseAt402 : coarseSpan 402 = true := by decide +kernel
theorem coarseAt403 : coarseSpan 403 = true := by decide +kernel
theorem coarseAt404 : coarseSpan 404 = true := by decide +kernel
theorem coarseAt405 : coarseSpan 405 = true := by decide +kernel
theorem coarseAt406 : coarseSpan 406 = true := by decide +kernel
theorem coarseAt407 : coarseSpan 407 = true := by decide +kernel
theorem coarseAt408 : coarseSpan 408 = true := by decide +kernel
theorem coarseAt409 : coarseSpan 409 = true := by decide +kernel
theorem coarseAt410 : coarseSpan 410 = true := by decide +kernel
theorem coarseAt411 : coarseSpan 411 = true := by decide +kernel
theorem coarseAt412 : coarseSpan 412 = true := by decide +kernel
theorem coarseAt413 : coarseSpan 413 = true := by decide +kernel
theorem coarseAt414 : coarseSpan 414 = true := by decide +kernel
theorem coarseAt415 : coarseSpan 415 = true := by decide +kernel

theorem coarse_12 : ∀ q, q < 32 → coarseSpan (384+q) = true
  | 0, _ => coarseAt384 | 1, _ => coarseAt385 | 2, _ => coarseAt386
  | 3, _ => coarseAt387 | 4, _ => coarseAt388 | 5, _ => coarseAt389
  | 6, _ => coarseAt390 | 7, _ => coarseAt391 | 8, _ => coarseAt392
  | 9, _ => coarseAt393 | 10, _ => coarseAt394 | 11, _ => coarseAt395
  | 12, _ => coarseAt396 | 13, _ => coarseAt397 | 14, _ => coarseAt398
  | 15, _ => coarseAt399 | 16, _ => coarseAt400 | 17, _ => coarseAt401
  | 18, _ => coarseAt402 | 19, _ => coarseAt403 | 20, _ => coarseAt404
  | 21, _ => coarseAt405 | 22, _ => coarseAt406 | 23, _ => coarseAt407
  | 24, _ => coarseAt408 | 25, _ => coarseAt409 | 26, _ => coarseAt410
  | 27, _ => coarseAt411 | 28, _ => coarseAt412 | 29, _ => coarseAt413
  | 30, _ => coarseAt414 | 31, _ => coarseAt415
  | q+32, h => absurd h (by omega)

end RealTables
