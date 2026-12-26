import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 4 of 128, ranks 16375 to 17742. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_004_0 : joinScan keyJoint noMark 16375 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_004_1 : joinScan keyJoint noMark 17055 [⟨0,86⟩] = some 588 := by
  rw [key_quick]
  decide +kernel

end PriceKey
