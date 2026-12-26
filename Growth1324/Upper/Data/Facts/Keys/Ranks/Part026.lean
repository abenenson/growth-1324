import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 8 of 128, ranks 32757 to 34124. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_008_0 : joinScan keyJoint noMark 32757 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_008_1 : joinScan keyJoint noMark 33437 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
