import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 42 of 128, ranks 172011 to 173378. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_042_0 : joinScan keyJoint noMark 172011 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_042_1 : joinScan keyJoint noMark 172691 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
