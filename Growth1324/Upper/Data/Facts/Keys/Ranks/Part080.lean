import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 26 of 128, ranks 106479 to 107846. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_026_0 : joinScan keyJoint noMark 106479 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_026_1 : joinScan keyJoint noMark 107159 [⟨0,86⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
