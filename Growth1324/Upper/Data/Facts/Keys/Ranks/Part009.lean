import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 3 of 128, ranks 12279 to 13646. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_003_0 : joinScan keyJoint noMark 12279 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_003_1 : joinScan keyJoint noMark 12959 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
