import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 95 of 128, ranks 390459 to 391818. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_095_2 : joinScan keyJoint noMark 390459 [⟨0,85⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_095_3 : joinScan keyJoint noMark 391139 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
