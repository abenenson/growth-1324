import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 107 of 128, ranks 438240 to 440124. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_107_0 : joinScan keyJoint noMark 438240 [⟨0,121⟩] = some 749 := by
  rw [key_quick]
  decide +kernel

theorem key_107_1 : joinScan keyJoint noMark 439208 [⟨0,113⟩,⟨13,0⟩] = some 769 := by
  rw [key_quick]
  decide +kernel

end PriceKey
