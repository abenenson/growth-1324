import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 80 of 128, ranks 327659 to 329026. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_080_0 : joinScan keyJoint noMark 327659 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_080_1 : joinScan keyJoint noMark 328339 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

end PriceKey
