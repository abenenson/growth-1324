import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 47 of 128, ranks 192491 to 193858. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_047_0 : joinScan keyJoint noMark 192491 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_047_1 : joinScan keyJoint noMark 193171 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
