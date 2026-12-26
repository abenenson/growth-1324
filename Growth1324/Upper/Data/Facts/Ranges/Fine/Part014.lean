import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 14336 to 15359 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt448 : fineSpan 448 = true := by decide +kernel
theorem fineAt449 : fineSpan 449 = true := by decide +kernel
theorem fineAt450 : fineSpan 450 = true := by decide +kernel
theorem fineAt451 : fineSpan 451 = true := by decide +kernel
theorem fineAt452 : fineSpan 452 = true := by decide +kernel
theorem fineAt453 : fineSpan 453 = true := by decide +kernel
theorem fineAt454 : fineSpan 454 = true := by decide +kernel
theorem fineAt455 : fineSpan 455 = true := by decide +kernel
theorem fineAt456 : fineSpan 456 = true := by decide +kernel
theorem fineAt457 : fineSpan 457 = true := by decide +kernel
theorem fineAt458 : fineSpan 458 = true := by decide +kernel
theorem fineAt459 : fineSpan 459 = true := by decide +kernel
theorem fineAt460 : fineSpan 460 = true := by decide +kernel
theorem fineAt461 : fineSpan 461 = true := by decide +kernel
theorem fineAt462 : fineSpan 462 = true := by decide +kernel
theorem fineAt463 : fineSpan 463 = true := by decide +kernel
theorem fineAt464 : fineSpan 464 = true := by decide +kernel
theorem fineAt465 : fineSpan 465 = true := by decide +kernel
theorem fineAt466 : fineSpan 466 = true := by decide +kernel
theorem fineAt467 : fineSpan 467 = true := by decide +kernel
theorem fineAt468 : fineSpan 468 = true := by decide +kernel
theorem fineAt469 : fineSpan 469 = true := by decide +kernel
theorem fineAt470 : fineSpan 470 = true := by decide +kernel
theorem fineAt471 : fineSpan 471 = true := by decide +kernel
theorem fineAt472 : fineSpan 472 = true := by decide +kernel
theorem fineAt473 : fineSpan 473 = true := by decide +kernel
theorem fineAt474 : fineSpan 474 = true := by decide +kernel
theorem fineAt475 : fineSpan 475 = true := by decide +kernel
theorem fineAt476 : fineSpan 476 = true := by decide +kernel
theorem fineAt477 : fineSpan 477 = true := by decide +kernel
theorem fineAt478 : fineSpan 478 = true := by decide +kernel
theorem fineAt479 : fineSpan 479 = true := by decide +kernel

theorem fine_14 : ∀ q, q < 32 → fineSpan (448+q) = true
  | 0, _ => fineAt448 | 1, _ => fineAt449 | 2, _ => fineAt450
  | 3, _ => fineAt451 | 4, _ => fineAt452 | 5, _ => fineAt453
  | 6, _ => fineAt454 | 7, _ => fineAt455 | 8, _ => fineAt456
  | 9, _ => fineAt457 | 10, _ => fineAt458 | 11, _ => fineAt459
  | 12, _ => fineAt460 | 13, _ => fineAt461 | 14, _ => fineAt462
  | 15, _ => fineAt463 | 16, _ => fineAt464 | 17, _ => fineAt465
  | 18, _ => fineAt466 | 19, _ => fineAt467 | 20, _ => fineAt468
  | 21, _ => fineAt469 | 22, _ => fineAt470 | 23, _ => fineAt471
  | 24, _ => fineAt472 | 25, _ => fineAt473 | 26, _ => fineAt474
  | 27, _ => fineAt475 | 28, _ => fineAt476 | 29, _ => fineAt477
  | 30, _ => fineAt478 | 31, _ => fineAt479
  | q+32, h => absurd h (by omega)

end RealTables
