import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 101 of 128, ranks 413667 to 415034. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_101_0 : joinScan keyJoint noMark 413667 [⟨0,85⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

theorem key_101_1 : joinScan keyJoint noMark 414347 [⟨0,86⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
