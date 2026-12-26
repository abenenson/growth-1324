import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 92 of 128, ranks 376811 to 377996. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_092_0 : joinScan keyJoint noMark 376811 [⟨66,50⟩] = some 409 := by
  rw [key_quick]
  decide +kernel

theorem key_092_1 : joinScan keyJoint noMark 377277 [⟨0,90⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

end PriceKey
