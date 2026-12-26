import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 63 of 128, ranks 258027 to 259394. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_063_0 : joinScan keyJoint noMark 258027 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_063_1 : joinScan keyJoint noMark 258707 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
