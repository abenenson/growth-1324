import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 15360 to 16383 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt480 : coarseSpan 480 = true := by decide +kernel
theorem coarseAt481 : coarseSpan 481 = true := by decide +kernel
theorem coarseAt482 : coarseSpan 482 = true := by decide +kernel
theorem coarseAt483 : coarseSpan 483 = true := by decide +kernel
theorem coarseAt484 : coarseSpan 484 = true := by decide +kernel
theorem coarseAt485 : coarseSpan 485 = true := by decide +kernel
theorem coarseAt486 : coarseSpan 486 = true := by decide +kernel
theorem coarseAt487 : coarseSpan 487 = true := by decide +kernel
theorem coarseAt488 : coarseSpan 488 = true := by decide +kernel
theorem coarseAt489 : coarseSpan 489 = true := by decide +kernel
theorem coarseAt490 : coarseSpan 490 = true := by decide +kernel
theorem coarseAt491 : coarseSpan 491 = true := by decide +kernel
theorem coarseAt492 : coarseSpan 492 = true := by decide +kernel
theorem coarseAt493 : coarseSpan 493 = true := by decide +kernel
theorem coarseAt494 : coarseSpan 494 = true := by decide +kernel
theorem coarseAt495 : coarseSpan 495 = true := by decide +kernel
theorem coarseAt496 : coarseSpan 496 = true := by decide +kernel
theorem coarseAt497 : coarseSpan 497 = true := by decide +kernel
theorem coarseAt498 : coarseSpan 498 = true := by decide +kernel
theorem coarseAt499 : coarseSpan 499 = true := by decide +kernel
theorem coarseAt500 : coarseSpan 500 = true := by decide +kernel
theorem coarseAt501 : coarseSpan 501 = true := by decide +kernel
theorem coarseAt502 : coarseSpan 502 = true := by decide +kernel
theorem coarseAt503 : coarseSpan 503 = true := by decide +kernel
theorem coarseAt504 : coarseSpan 504 = true := by decide +kernel
theorem coarseAt505 : coarseSpan 505 = true := by decide +kernel
theorem coarseAt506 : coarseSpan 506 = true := by decide +kernel
theorem coarseAt507 : coarseSpan 507 = true := by decide +kernel
theorem coarseAt508 : coarseSpan 508 = true := by decide +kernel
theorem coarseAt509 : coarseSpan 509 = true := by decide +kernel
theorem coarseAt510 : coarseSpan 510 = true := by decide +kernel
theorem coarseAt511 : coarseSpan 511 = true := by decide +kernel

theorem coarse_15 : ∀ q, q < 32 → coarseSpan (480+q) = true
  | 0, _ => coarseAt480 | 1, _ => coarseAt481 | 2, _ => coarseAt482
  | 3, _ => coarseAt483 | 4, _ => coarseAt484 | 5, _ => coarseAt485
  | 6, _ => coarseAt486 | 7, _ => coarseAt487 | 8, _ => coarseAt488
  | 9, _ => coarseAt489 | 10, _ => coarseAt490 | 11, _ => coarseAt491
  | 12, _ => coarseAt492 | 13, _ => coarseAt493 | 14, _ => coarseAt494
  | 15, _ => coarseAt495 | 16, _ => coarseAt496 | 17, _ => coarseAt497
  | 18, _ => coarseAt498 | 19, _ => coarseAt499 | 20, _ => coarseAt500
  | 21, _ => coarseAt501 | 22, _ => coarseAt502 | 23, _ => coarseAt503
  | 24, _ => coarseAt504 | 25, _ => coarseAt505 | 26, _ => coarseAt506
  | 27, _ => coarseAt507 | 28, _ => coarseAt508 | 29, _ => coarseAt509
  | 30, _ => coarseAt510 | 31, _ => coarseAt511
  | q+32, h => absurd h (by omega)

end RealTables
