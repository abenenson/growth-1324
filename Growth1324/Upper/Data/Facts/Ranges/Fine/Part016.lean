import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 16384 to 16795 of the fine tier on the stored fold bank, 32 sites a test except 28 in the last. -/
namespace RealTables

theorem fineAt512 : fineSpan 512 = true := by decide +kernel
theorem fineAt513 : fineSpan 513 = true := by decide +kernel
theorem fineAt514 : fineSpan 514 = true := by decide +kernel
theorem fineAt515 : fineSpan 515 = true := by decide +kernel
theorem fineAt516 : fineSpan 516 = true := by decide +kernel
theorem fineAt517 : fineSpan 517 = true := by decide +kernel
theorem fineAt518 : fineSpan 518 = true := by decide +kernel
theorem fineAt519 : fineSpan 519 = true := by decide +kernel
theorem fineAt520 : fineSpan 520 = true := by decide +kernel
theorem fineAt521 : fineSpan 521 = true := by decide +kernel
theorem fineAt522 : fineSpan 522 = true := by decide +kernel
theorem fineAt523 : fineSpan 523 = true := by decide +kernel
theorem fineAt524 : fineSpan 524 = true := by decide +kernel

theorem fine_16 : ∀ q, q < 13 → fineSpan (512+q) = true
  | 0, _ => fineAt512 | 1, _ => fineAt513 | 2, _ => fineAt514
  | 3, _ => fineAt515 | 4, _ => fineAt516 | 5, _ => fineAt517
  | 6, _ => fineAt518 | 7, _ => fineAt519 | 8, _ => fineAt520
  | 9, _ => fineAt521 | 10, _ => fineAt522 | 11, _ => fineAt523
  | 12, _ => fineAt524
  | q+13, h => absurd h (by omega)

end RealTables
