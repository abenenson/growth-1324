import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 28 of 128, ranks 114669 to 116036. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_028_0 : joinScan keyJoint noMark 114669 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_028_1 : joinScan keyJoint noMark 115349 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

end PriceKey
