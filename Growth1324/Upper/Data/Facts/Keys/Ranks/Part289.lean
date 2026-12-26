import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 95 of 128, ranks 389091 to 390458. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_095_0 : joinScan keyJoint noMark 389091 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_095_1 : joinScan keyJoint noMark 389771 [⟨0,86⟩] = some 560 := by
  rw [key_quick]
  decide +kernel

end PriceKey
