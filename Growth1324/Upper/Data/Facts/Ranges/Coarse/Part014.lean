import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 14336 to 15359 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt448 : coarseSpan 448 = true := by decide +kernel
theorem coarseAt449 : coarseSpan 449 = true := by decide +kernel
theorem coarseAt450 : coarseSpan 450 = true := by decide +kernel
theorem coarseAt451 : coarseSpan 451 = true := by decide +kernel
theorem coarseAt452 : coarseSpan 452 = true := by decide +kernel
theorem coarseAt453 : coarseSpan 453 = true := by decide +kernel
theorem coarseAt454 : coarseSpan 454 = true := by decide +kernel
theorem coarseAt455 : coarseSpan 455 = true := by decide +kernel
theorem coarseAt456 : coarseSpan 456 = true := by decide +kernel
theorem coarseAt457 : coarseSpan 457 = true := by decide +kernel
theorem coarseAt458 : coarseSpan 458 = true := by decide +kernel
theorem coarseAt459 : coarseSpan 459 = true := by decide +kernel
theorem coarseAt460 : coarseSpan 460 = true := by decide +kernel
theorem coarseAt461 : coarseSpan 461 = true := by decide +kernel
theorem coarseAt462 : coarseSpan 462 = true := by decide +kernel
theorem coarseAt463 : coarseSpan 463 = true := by decide +kernel
theorem coarseAt464 : coarseSpan 464 = true := by decide +kernel
theorem coarseAt465 : coarseSpan 465 = true := by decide +kernel
theorem coarseAt466 : coarseSpan 466 = true := by decide +kernel
theorem coarseAt467 : coarseSpan 467 = true := by decide +kernel
theorem coarseAt468 : coarseSpan 468 = true := by decide +kernel
theorem coarseAt469 : coarseSpan 469 = true := by decide +kernel
theorem coarseAt470 : coarseSpan 470 = true := by decide +kernel
theorem coarseAt471 : coarseSpan 471 = true := by decide +kernel
theorem coarseAt472 : coarseSpan 472 = true := by decide +kernel
theorem coarseAt473 : coarseSpan 473 = true := by decide +kernel
theorem coarseAt474 : coarseSpan 474 = true := by decide +kernel
theorem coarseAt475 : coarseSpan 475 = true := by decide +kernel
theorem coarseAt476 : coarseSpan 476 = true := by decide +kernel
theorem coarseAt477 : coarseSpan 477 = true := by decide +kernel
theorem coarseAt478 : coarseSpan 478 = true := by decide +kernel
theorem coarseAt479 : coarseSpan 479 = true := by decide +kernel

theorem coarse_14 : ∀ q, q < 32 → coarseSpan (448+q) = true
  | 0, _ => coarseAt448 | 1, _ => coarseAt449 | 2, _ => coarseAt450
  | 3, _ => coarseAt451 | 4, _ => coarseAt452 | 5, _ => coarseAt453
  | 6, _ => coarseAt454 | 7, _ => coarseAt455 | 8, _ => coarseAt456
  | 9, _ => coarseAt457 | 10, _ => coarseAt458 | 11, _ => coarseAt459
  | 12, _ => coarseAt460 | 13, _ => coarseAt461 | 14, _ => coarseAt462
  | 15, _ => coarseAt463 | 16, _ => coarseAt464 | 17, _ => coarseAt465
  | 18, _ => coarseAt466 | 19, _ => coarseAt467 | 20, _ => coarseAt468
  | 21, _ => coarseAt469 | 22, _ => coarseAt470 | 23, _ => coarseAt471
  | 24, _ => coarseAt472 | 25, _ => coarseAt473 | 26, _ => coarseAt474
  | 27, _ => coarseAt475 | 28, _ => coarseAt476 | 29, _ => coarseAt477
  | 30, _ => coarseAt478 | 31, _ => coarseAt479
  | q+32, h => absurd h (by omega)

end RealTables
