import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 15 of 128, ranks 61429 to 62796. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_015_0 : joinScan keyJoint noMark 61429 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_015_1 : joinScan keyJoint noMark 62109 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
