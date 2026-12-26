import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 16384 to 16795 of the coarse tier on the stored fold bank, 32 sites a test except 28 in the last. -/
namespace RealTables

theorem coarseAt512 : coarseSpan 512 = true := by decide +kernel
theorem coarseAt513 : coarseSpan 513 = true := by decide +kernel
theorem coarseAt514 : coarseSpan 514 = true := by decide +kernel
theorem coarseAt515 : coarseSpan 515 = true := by decide +kernel
theorem coarseAt516 : coarseSpan 516 = true := by decide +kernel
theorem coarseAt517 : coarseSpan 517 = true := by decide +kernel
theorem coarseAt518 : coarseSpan 518 = true := by decide +kernel
theorem coarseAt519 : coarseSpan 519 = true := by decide +kernel
theorem coarseAt520 : coarseSpan 520 = true := by decide +kernel
theorem coarseAt521 : coarseSpan 521 = true := by decide +kernel
theorem coarseAt522 : coarseSpan 522 = true := by decide +kernel
theorem coarseAt523 : coarseSpan 523 = true := by decide +kernel
theorem coarseAt524 : coarseSpan 524 = true := by decide +kernel

theorem coarse_16 : ∀ q, q < 13 → coarseSpan (512+q) = true
  | 0, _ => coarseAt512 | 1, _ => coarseAt513 | 2, _ => coarseAt514
  | 3, _ => coarseAt515 | 4, _ => coarseAt516 | 5, _ => coarseAt517
  | 6, _ => coarseAt518 | 7, _ => coarseAt519 | 8, _ => coarseAt520
  | 9, _ => coarseAt521 | 10, _ => coarseAt522 | 11, _ => coarseAt523
  | 12, _ => coarseAt524
  | q+13, h => absurd h (by omega)

end RealTables
