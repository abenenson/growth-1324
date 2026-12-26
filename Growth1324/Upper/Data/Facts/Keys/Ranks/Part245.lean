import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 80 of 128, ranks 329027 to 330386. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_080_2 : joinScan keyJoint noMark 329027 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_080_3 : joinScan keyJoint noMark 329707 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

end PriceKey
