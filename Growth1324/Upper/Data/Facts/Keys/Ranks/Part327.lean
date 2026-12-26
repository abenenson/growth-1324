import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 107 of 128, ranks 440125 to 440511. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_107_2 : joinScan keyJoint noMark 440125 [⟨193,0⟩] = some 193 := by
  rw [key_quick]
  decide +kernel

theorem key_107_3 : joinScan keyJoint noMark 440318 [⟨194,0⟩] = some 194 := by
  rw [key_quick]
  decide +kernel

end PriceKey
