import Growth1324.Upper.Check.Production.Join.WalkField
import Growth1324.Upper.Check.Payments.Sites.StoredBanks

/-! The weight and the rank of states 0 to 12287 in the packed table and in the payment bank, in 24
blocks of 512. One theorem for each block keeps the kernel's cache small. -/
namespace RealTables
open PaySites

theorem stateAt0 : block 23714 (stateOK bank) 0 = true := by decide +kernel
theorem stateAt1 : block 23714 (stateOK bank) 1 = true := by decide +kernel
theorem stateAt2 : block 23714 (stateOK bank) 2 = true := by decide +kernel
theorem stateAt3 : block 23714 (stateOK bank) 3 = true := by decide +kernel
theorem stateAt4 : block 23714 (stateOK bank) 4 = true := by decide +kernel
theorem stateAt5 : block 23714 (stateOK bank) 5 = true := by decide +kernel
theorem stateAt6 : block 23714 (stateOK bank) 6 = true := by decide +kernel
theorem stateAt7 : block 23714 (stateOK bank) 7 = true := by decide +kernel
theorem stateAt8 : block 23714 (stateOK bank) 8 = true := by decide +kernel
theorem stateAt9 : block 23714 (stateOK bank) 9 = true := by decide +kernel
theorem stateAt10 : block 23714 (stateOK bank) 10 = true := by decide +kernel
theorem stateAt11 : block 23714 (stateOK bank) 11 = true := by decide +kernel
theorem stateAt12 : block 23714 (stateOK bank) 12 = true := by decide +kernel
theorem stateAt13 : block 23714 (stateOK bank) 13 = true := by decide +kernel
theorem stateAt14 : block 23714 (stateOK bank) 14 = true := by decide +kernel
theorem stateAt15 : block 23714 (stateOK bank) 15 = true := by decide +kernel
theorem stateAt16 : block 23714 (stateOK bank) 16 = true := by decide +kernel
theorem stateAt17 : block 23714 (stateOK bank) 17 = true := by decide +kernel
theorem stateAt18 : block 23714 (stateOK bank) 18 = true := by decide +kernel
theorem stateAt19 : block 23714 (stateOK bank) 19 = true := by decide +kernel
theorem stateAt20 : block 23714 (stateOK bank) 20 = true := by decide +kernel
theorem stateAt21 : block 23714 (stateOK bank) 21 = true := by decide +kernel
theorem stateAt22 : block 23714 (stateOK bank) 22 = true := by decide +kernel
theorem stateAt23 : block 23714 (stateOK bank) 23 = true := by decide +kernel

theorem states_low : ∀ m, m < 24 → block 23714 (stateOK bank) m = true
  | 0, _ => stateAt0 | 1, _ => stateAt1 | 2, _ => stateAt2 | 3, _ => stateAt3
  | 4, _ => stateAt4 | 5, _ => stateAt5 | 6, _ => stateAt6 | 7, _ => stateAt7
  | 8, _ => stateAt8 | 9, _ => stateAt9 | 10, _ => stateAt10 | 11, _ => stateAt11
  | 12, _ => stateAt12 | 13, _ => stateAt13 | 14, _ => stateAt14 | 15, _ => stateAt15
  | 16, _ => stateAt16 | 17, _ => stateAt17 | 18, _ => stateAt18 | 19, _ => stateAt19
  | 20, _ => stateAt20 | 21, _ => stateAt21 | 22, _ => stateAt22 | 23, _ => stateAt23
  | m+24, h => absurd h (by omega)

end RealTables
