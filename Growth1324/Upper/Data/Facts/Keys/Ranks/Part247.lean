import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 81 of 128, ranks 331755 to 333122. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_081_0 : joinScan keyJoint noMark 331755 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_081_1 : joinScan keyJoint noMark 332435 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

end PriceKey
