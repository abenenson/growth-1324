import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 85 of 128, ranks 348139 to 349506. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_085_0 : joinScan keyJoint noMark 348139 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_085_1 : joinScan keyJoint noMark 348819 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
