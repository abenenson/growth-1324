import Growth1324.Upper.Check.Production.Join.WalkField
import Growth1324.Upper.Check.Payments.Sites.StoredBanks

/-! The weight and the rank of states 12288 to 23713 in the packed table and in the payment bank, in
23 blocks of 512. -/
namespace RealTables
open PaySites

theorem stateAt24 : block 23714 (stateOK bank) 24 = true := by decide +kernel
theorem stateAt25 : block 23714 (stateOK bank) 25 = true := by decide +kernel
theorem stateAt26 : block 23714 (stateOK bank) 26 = true := by decide +kernel
theorem stateAt27 : block 23714 (stateOK bank) 27 = true := by decide +kernel
theorem stateAt28 : block 23714 (stateOK bank) 28 = true := by decide +kernel
theorem stateAt29 : block 23714 (stateOK bank) 29 = true := by decide +kernel
theorem stateAt30 : block 23714 (stateOK bank) 30 = true := by decide +kernel
theorem stateAt31 : block 23714 (stateOK bank) 31 = true := by decide +kernel
theorem stateAt32 : block 23714 (stateOK bank) 32 = true := by decide +kernel
theorem stateAt33 : block 23714 (stateOK bank) 33 = true := by decide +kernel
theorem stateAt34 : block 23714 (stateOK bank) 34 = true := by decide +kernel
theorem stateAt35 : block 23714 (stateOK bank) 35 = true := by decide +kernel
theorem stateAt36 : block 23714 (stateOK bank) 36 = true := by decide +kernel
theorem stateAt37 : block 23714 (stateOK bank) 37 = true := by decide +kernel
theorem stateAt38 : block 23714 (stateOK bank) 38 = true := by decide +kernel
theorem stateAt39 : block 23714 (stateOK bank) 39 = true := by decide +kernel
theorem stateAt40 : block 23714 (stateOK bank) 40 = true := by decide +kernel
theorem stateAt41 : block 23714 (stateOK bank) 41 = true := by decide +kernel
theorem stateAt42 : block 23714 (stateOK bank) 42 = true := by decide +kernel
theorem stateAt43 : block 23714 (stateOK bank) 43 = true := by decide +kernel
theorem stateAt44 : block 23714 (stateOK bank) 44 = true := by decide +kernel
theorem stateAt45 : block 23714 (stateOK bank) 45 = true := by decide +kernel
theorem stateAt46 : block 23714 (stateOK bank) 46 = true := by decide +kernel

theorem states_next : ∀ m, m < 23 → block 23714 (stateOK bank) (24+m) = true
  | 0, _ => stateAt24 | 1, _ => stateAt25 | 2, _ => stateAt26 | 3, _ => stateAt27
  | 4, _ => stateAt28 | 5, _ => stateAt29 | 6, _ => stateAt30 | 7, _ => stateAt31
  | 8, _ => stateAt32 | 9, _ => stateAt33 | 10, _ => stateAt34 | 11, _ => stateAt35
  | 12, _ => stateAt36 | 13, _ => stateAt37 | 14, _ => stateAt38 | 15, _ => stateAt39
  | 16, _ => stateAt40 | 17, _ => stateAt41 | 18, _ => stateAt42 | 19, _ => stateAt43
  | 20, _ => stateAt44 | 21, _ => stateAt45 | 22, _ => stateAt46
  | m+23, h => absurd h (by omega)

theorem states_high : ∀ m, 24 ≤ m → m < 47 → block 23714 (stateOK bank) m = true := by
  intro m a h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  exact states_next n (by omega)

end RealTables
