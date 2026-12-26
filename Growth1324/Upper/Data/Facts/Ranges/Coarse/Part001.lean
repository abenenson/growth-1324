import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 1024 to 2047 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt32 : coarseSpan 32 = true := by decide +kernel
theorem coarseAt33 : coarseSpan 33 = true := by decide +kernel
theorem coarseAt34 : coarseSpan 34 = true := by decide +kernel
theorem coarseAt35 : coarseSpan 35 = true := by decide +kernel
theorem coarseAt36 : coarseSpan 36 = true := by decide +kernel
theorem coarseAt37 : coarseSpan 37 = true := by decide +kernel
theorem coarseAt38 : coarseSpan 38 = true := by decide +kernel
theorem coarseAt39 : coarseSpan 39 = true := by decide +kernel
theorem coarseAt40 : coarseSpan 40 = true := by decide +kernel
theorem coarseAt41 : coarseSpan 41 = true := by decide +kernel
theorem coarseAt42 : coarseSpan 42 = true := by decide +kernel
theorem coarseAt43 : coarseSpan 43 = true := by decide +kernel
theorem coarseAt44 : coarseSpan 44 = true := by decide +kernel
theorem coarseAt45 : coarseSpan 45 = true := by decide +kernel
theorem coarseAt46 : coarseSpan 46 = true := by decide +kernel
theorem coarseAt47 : coarseSpan 47 = true := by decide +kernel
theorem coarseAt48 : coarseSpan 48 = true := by decide +kernel
theorem coarseAt49 : coarseSpan 49 = true := by decide +kernel
theorem coarseAt50 : coarseSpan 50 = true := by decide +kernel
theorem coarseAt51 : coarseSpan 51 = true := by decide +kernel
theorem coarseAt52 : coarseSpan 52 = true := by decide +kernel
theorem coarseAt53 : coarseSpan 53 = true := by decide +kernel
theorem coarseAt54 : coarseSpan 54 = true := by decide +kernel
theorem coarseAt55 : coarseSpan 55 = true := by decide +kernel
theorem coarseAt56 : coarseSpan 56 = true := by decide +kernel
theorem coarseAt57 : coarseSpan 57 = true := by decide +kernel
theorem coarseAt58 : coarseSpan 58 = true := by decide +kernel
theorem coarseAt59 : coarseSpan 59 = true := by decide +kernel
theorem coarseAt60 : coarseSpan 60 = true := by decide +kernel
theorem coarseAt61 : coarseSpan 61 = true := by decide +kernel
theorem coarseAt62 : coarseSpan 62 = true := by decide +kernel
theorem coarseAt63 : coarseSpan 63 = true := by decide +kernel

theorem coarse_01 : ∀ q, q < 32 → coarseSpan (32+q) = true
  | 0, _ => coarseAt32 | 1, _ => coarseAt33 | 2, _ => coarseAt34
  | 3, _ => coarseAt35 | 4, _ => coarseAt36 | 5, _ => coarseAt37
  | 6, _ => coarseAt38 | 7, _ => coarseAt39 | 8, _ => coarseAt40
  | 9, _ => coarseAt41 | 10, _ => coarseAt42 | 11, _ => coarseAt43
  | 12, _ => coarseAt44 | 13, _ => coarseAt45 | 14, _ => coarseAt46
  | 15, _ => coarseAt47 | 16, _ => coarseAt48 | 17, _ => coarseAt49
  | 18, _ => coarseAt50 | 19, _ => coarseAt51 | 20, _ => coarseAt52
  | 21, _ => coarseAt53 | 22, _ => coarseAt54 | 23, _ => coarseAt55
  | 24, _ => coarseAt56 | 25, _ => coarseAt57 | 26, _ => coarseAt58
  | 27, _ => coarseAt59 | 28, _ => coarseAt60 | 29, _ => coarseAt61
  | 30, _ => coarseAt62 | 31, _ => coarseAt63
  | q+32, h => absurd h (by omega)

end RealTables
