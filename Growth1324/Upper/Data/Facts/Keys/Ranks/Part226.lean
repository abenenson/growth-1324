import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 74 of 128, ranks 303083 to 304450. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_074_0 : joinScan keyJoint noMark 303083 [⟨0,85⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_074_1 : joinScan keyJoint noMark 303763 [⟨0,86⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

end PriceKey
