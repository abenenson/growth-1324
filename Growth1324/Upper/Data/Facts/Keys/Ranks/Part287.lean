import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 94 of 128, ranks 387445 to 388334. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_094_2 : joinScan keyJoint noMark 387445 [⟨0,24⟩,⟨207,0⟩] = some 375 := by
  rw [key_quick]
  decide +kernel

theorem key_094_3 : joinScan keyJoint noMark 387844 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_094_4 : joinScan keyJoint noMark 388090 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

end PriceKey
