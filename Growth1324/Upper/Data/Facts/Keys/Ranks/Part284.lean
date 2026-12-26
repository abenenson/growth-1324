import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 93 of 128, ranks 382269 to 383628. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_093_2 : joinScan keyJoint noMark 382269 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_093_3 : joinScan keyJoint noMark 382949 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
