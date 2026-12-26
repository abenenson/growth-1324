import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 18 of 128, ranks 73717 to 75084. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_018_0 : joinScan keyJoint noMark 73717 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_018_1 : joinScan keyJoint noMark 74397 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
