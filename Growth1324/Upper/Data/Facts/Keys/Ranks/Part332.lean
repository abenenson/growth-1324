import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 109 of 128, ranks 446429 to 447796. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_109_0 : joinScan keyJoint noMark 446429 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_109_1 : joinScan keyJoint noMark 447109 [⟨0,86⟩] = some 546 := by
  rw [key_quick]
  decide +kernel

end PriceKey
