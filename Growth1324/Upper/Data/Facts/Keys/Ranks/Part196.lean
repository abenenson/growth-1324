import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 64 of 128, ranks 262123 to 263490. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_064_0 : joinScan keyJoint noMark 262123 [⟨0,85⟩] = some 294 := by
  rw [key_quick]
  decide +kernel

theorem key_064_1 : joinScan keyJoint noMark 262803 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
