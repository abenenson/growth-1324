import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 93 of 128, ranks 380901 to 382268. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_093_0 : joinScan keyJoint noMark 380901 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_093_1 : joinScan keyJoint noMark 381581 [⟨0,86⟩] = some 448 := by
  rw [key_quick]
  decide +kernel

end PriceKey
