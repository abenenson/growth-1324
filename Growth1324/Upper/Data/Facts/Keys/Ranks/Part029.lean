import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 9 of 128, ranks 36853 to 38220. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_009_0 : joinScan keyJoint noMark 36853 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_009_1 : joinScan keyJoint noMark 37533 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
