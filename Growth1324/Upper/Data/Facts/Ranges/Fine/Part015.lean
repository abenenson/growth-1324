import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 15360 to 16383 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt480 : fineSpan 480 = true := by decide +kernel
theorem fineAt481 : fineSpan 481 = true := by decide +kernel
theorem fineAt482 : fineSpan 482 = true := by decide +kernel
theorem fineAt483 : fineSpan 483 = true := by decide +kernel
theorem fineAt484 : fineSpan 484 = true := by decide +kernel
theorem fineAt485 : fineSpan 485 = true := by decide +kernel
theorem fineAt486 : fineSpan 486 = true := by decide +kernel
theorem fineAt487 : fineSpan 487 = true := by decide +kernel
theorem fineAt488 : fineSpan 488 = true := by decide +kernel
theorem fineAt489 : fineSpan 489 = true := by decide +kernel
theorem fineAt490 : fineSpan 490 = true := by decide +kernel
theorem fineAt491 : fineSpan 491 = true := by decide +kernel
theorem fineAt492 : fineSpan 492 = true := by decide +kernel
theorem fineAt493 : fineSpan 493 = true := by decide +kernel
theorem fineAt494 : fineSpan 494 = true := by decide +kernel
theorem fineAt495 : fineSpan 495 = true := by decide +kernel
theorem fineAt496 : fineSpan 496 = true := by decide +kernel
theorem fineAt497 : fineSpan 497 = true := by decide +kernel
theorem fineAt498 : fineSpan 498 = true := by decide +kernel
theorem fineAt499 : fineSpan 499 = true := by decide +kernel
theorem fineAt500 : fineSpan 500 = true := by decide +kernel
theorem fineAt501 : fineSpan 501 = true := by decide +kernel
theorem fineAt502 : fineSpan 502 = true := by decide +kernel
theorem fineAt503 : fineSpan 503 = true := by decide +kernel
theorem fineAt504 : fineSpan 504 = true := by decide +kernel
theorem fineAt505 : fineSpan 505 = true := by decide +kernel
theorem fineAt506 : fineSpan 506 = true := by decide +kernel
theorem fineAt507 : fineSpan 507 = true := by decide +kernel
theorem fineAt508 : fineSpan 508 = true := by decide +kernel
theorem fineAt509 : fineSpan 509 = true := by decide +kernel
theorem fineAt510 : fineSpan 510 = true := by decide +kernel
theorem fineAt511 : fineSpan 511 = true := by decide +kernel

theorem fine_15 : ∀ q, q < 32 → fineSpan (480+q) = true
  | 0, _ => fineAt480 | 1, _ => fineAt481 | 2, _ => fineAt482
  | 3, _ => fineAt483 | 4, _ => fineAt484 | 5, _ => fineAt485
  | 6, _ => fineAt486 | 7, _ => fineAt487 | 8, _ => fineAt488
  | 9, _ => fineAt489 | 10, _ => fineAt490 | 11, _ => fineAt491
  | 12, _ => fineAt492 | 13, _ => fineAt493 | 14, _ => fineAt494
  | 15, _ => fineAt495 | 16, _ => fineAt496 | 17, _ => fineAt497
  | 18, _ => fineAt498 | 19, _ => fineAt499 | 20, _ => fineAt500
  | 21, _ => fineAt501 | 22, _ => fineAt502 | 23, _ => fineAt503
  | 24, _ => fineAt504 | 25, _ => fineAt505 | 26, _ => fineAt506
  | 27, _ => fineAt507 | 28, _ => fineAt508 | 29, _ => fineAt509
  | 30, _ => fineAt510 | 31, _ => fineAt511
  | q+32, h => absurd h (by omega)

end RealTables
