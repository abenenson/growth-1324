import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 100 of 128, ranks 409571 to 410938. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_100_0 : joinScan keyJoint noMark 409571 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_100_1 : joinScan keyJoint noMark 410251 [⟨0,86⟩] = some 588 := by
  rw [key_quick]
  decide +kernel

end PriceKey
