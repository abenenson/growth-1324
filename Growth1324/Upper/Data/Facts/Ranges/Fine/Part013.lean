import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 13312 to 14335 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt416 : fineSpan 416 = true := by decide +kernel
theorem fineAt417 : fineSpan 417 = true := by decide +kernel
theorem fineAt418 : fineSpan 418 = true := by decide +kernel
theorem fineAt419 : fineSpan 419 = true := by decide +kernel
theorem fineAt420 : fineSpan 420 = true := by decide +kernel
theorem fineAt421 : fineSpan 421 = true := by decide +kernel
theorem fineAt422 : fineSpan 422 = true := by decide +kernel
theorem fineAt423 : fineSpan 423 = true := by decide +kernel
theorem fineAt424 : fineSpan 424 = true := by decide +kernel
theorem fineAt425 : fineSpan 425 = true := by decide +kernel
theorem fineAt426 : fineSpan 426 = true := by decide +kernel
theorem fineAt427 : fineSpan 427 = true := by decide +kernel
theorem fineAt428 : fineSpan 428 = true := by decide +kernel
theorem fineAt429 : fineSpan 429 = true := by decide +kernel
theorem fineAt430 : fineSpan 430 = true := by decide +kernel
theorem fineAt431 : fineSpan 431 = true := by decide +kernel
theorem fineAt432 : fineSpan 432 = true := by decide +kernel
theorem fineAt433 : fineSpan 433 = true := by decide +kernel
theorem fineAt434 : fineSpan 434 = true := by decide +kernel
theorem fineAt435 : fineSpan 435 = true := by decide +kernel
theorem fineAt436 : fineSpan 436 = true := by decide +kernel
theorem fineAt437 : fineSpan 437 = true := by decide +kernel
theorem fineAt438 : fineSpan 438 = true := by decide +kernel
theorem fineAt439 : fineSpan 439 = true := by decide +kernel
theorem fineAt440 : fineSpan 440 = true := by decide +kernel
theorem fineAt441 : fineSpan 441 = true := by decide +kernel
theorem fineAt442 : fineSpan 442 = true := by decide +kernel
theorem fineAt443 : fineSpan 443 = true := by decide +kernel
theorem fineAt444 : fineSpan 444 = true := by decide +kernel
theorem fineAt445 : fineSpan 445 = true := by decide +kernel
theorem fineAt446 : fineSpan 446 = true := by decide +kernel
theorem fineAt447 : fineSpan 447 = true := by decide +kernel

theorem fine_13 : ∀ q, q < 32 → fineSpan (416+q) = true
  | 0, _ => fineAt416 | 1, _ => fineAt417 | 2, _ => fineAt418
  | 3, _ => fineAt419 | 4, _ => fineAt420 | 5, _ => fineAt421
  | 6, _ => fineAt422 | 7, _ => fineAt423 | 8, _ => fineAt424
  | 9, _ => fineAt425 | 10, _ => fineAt426 | 11, _ => fineAt427
  | 12, _ => fineAt428 | 13, _ => fineAt429 | 14, _ => fineAt430
  | 15, _ => fineAt431 | 16, _ => fineAt432 | 17, _ => fineAt433
  | 18, _ => fineAt434 | 19, _ => fineAt435 | 20, _ => fineAt436
  | 21, _ => fineAt437 | 22, _ => fineAt438 | 23, _ => fineAt439
  | 24, _ => fineAt440 | 25, _ => fineAt441 | 26, _ => fineAt442
  | 27, _ => fineAt443 | 28, _ => fineAt444 | 29, _ => fineAt445
  | 30, _ => fineAt446 | 31, _ => fineAt447
  | q+32, h => absurd h (by omega)

end RealTables
