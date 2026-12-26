import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 34 of 128, ranks 140613 to 141972. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_034_2 : joinScan keyJoint noMark 140613 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_034_3 : joinScan keyJoint noMark 141293 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
