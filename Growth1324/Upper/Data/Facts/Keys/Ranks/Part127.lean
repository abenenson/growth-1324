import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 41 of 128, ranks 167915 to 169282. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_041_0 : joinScan keyJoint noMark 167915 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_041_1 : joinScan keyJoint noMark 168595 [⟨0,86⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
