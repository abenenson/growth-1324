import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 13312 to 14335 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt416 : coarseSpan 416 = true := by decide +kernel
theorem coarseAt417 : coarseSpan 417 = true := by decide +kernel
theorem coarseAt418 : coarseSpan 418 = true := by decide +kernel
theorem coarseAt419 : coarseSpan 419 = true := by decide +kernel
theorem coarseAt420 : coarseSpan 420 = true := by decide +kernel
theorem coarseAt421 : coarseSpan 421 = true := by decide +kernel
theorem coarseAt422 : coarseSpan 422 = true := by decide +kernel
theorem coarseAt423 : coarseSpan 423 = true := by decide +kernel
theorem coarseAt424 : coarseSpan 424 = true := by decide +kernel
theorem coarseAt425 : coarseSpan 425 = true := by decide +kernel
theorem coarseAt426 : coarseSpan 426 = true := by decide +kernel
theorem coarseAt427 : coarseSpan 427 = true := by decide +kernel
theorem coarseAt428 : coarseSpan 428 = true := by decide +kernel
theorem coarseAt429 : coarseSpan 429 = true := by decide +kernel
theorem coarseAt430 : coarseSpan 430 = true := by decide +kernel
theorem coarseAt431 : coarseSpan 431 = true := by decide +kernel
theorem coarseAt432 : coarseSpan 432 = true := by decide +kernel
theorem coarseAt433 : coarseSpan 433 = true := by decide +kernel
theorem coarseAt434 : coarseSpan 434 = true := by decide +kernel
theorem coarseAt435 : coarseSpan 435 = true := by decide +kernel
theorem coarseAt436 : coarseSpan 436 = true := by decide +kernel
theorem coarseAt437 : coarseSpan 437 = true := by decide +kernel
theorem coarseAt438 : coarseSpan 438 = true := by decide +kernel
theorem coarseAt439 : coarseSpan 439 = true := by decide +kernel
theorem coarseAt440 : coarseSpan 440 = true := by decide +kernel
theorem coarseAt441 : coarseSpan 441 = true := by decide +kernel
theorem coarseAt442 : coarseSpan 442 = true := by decide +kernel
theorem coarseAt443 : coarseSpan 443 = true := by decide +kernel
theorem coarseAt444 : coarseSpan 444 = true := by decide +kernel
theorem coarseAt445 : coarseSpan 445 = true := by decide +kernel
theorem coarseAt446 : coarseSpan 446 = true := by decide +kernel
theorem coarseAt447 : coarseSpan 447 = true := by decide +kernel

theorem coarse_13 : ∀ q, q < 32 → coarseSpan (416+q) = true
  | 0, _ => coarseAt416 | 1, _ => coarseAt417 | 2, _ => coarseAt418
  | 3, _ => coarseAt419 | 4, _ => coarseAt420 | 5, _ => coarseAt421
  | 6, _ => coarseAt422 | 7, _ => coarseAt423 | 8, _ => coarseAt424
  | 9, _ => coarseAt425 | 10, _ => coarseAt426 | 11, _ => coarseAt427
  | 12, _ => coarseAt428 | 13, _ => coarseAt429 | 14, _ => coarseAt430
  | 15, _ => coarseAt431 | 16, _ => coarseAt432 | 17, _ => coarseAt433
  | 18, _ => coarseAt434 | 19, _ => coarseAt435 | 20, _ => coarseAt436
  | 21, _ => coarseAt437 | 22, _ => coarseAt438 | 23, _ => coarseAt439
  | 24, _ => coarseAt440 | 25, _ => coarseAt441 | 26, _ => coarseAt442
  | 27, _ => coarseAt443 | 28, _ => coarseAt444 | 29, _ => coarseAt445
  | 30, _ => coarseAt446 | 31, _ => coarseAt447
  | q+32, h => absurd h (by omega)

end RealTables
