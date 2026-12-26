import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 48 of 128, ranks 196587 to 197954. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_048_0 : joinScan keyJoint noMark 196587 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_048_1 : joinScan keyJoint noMark 197267 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
