import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 50 of 128, ranks 206147 to 207506. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_050_2 : joinScan keyJoint noMark 206147 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_050_3 : joinScan keyJoint noMark 206827 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
