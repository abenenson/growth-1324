import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 5 of 128, ranks 23255 to 23779. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_005_5 : joinScan keyJoint noMark 23255 [⟨262,0⟩] = some 262 := by
  rw [key_quick]
  decide +kernel

theorem key_005_6 : joinScan keyJoint noMark 23517 [⟨263,0⟩] = some 263 := by
  rw [key_quick]
  decide +kernel

end PriceKey
