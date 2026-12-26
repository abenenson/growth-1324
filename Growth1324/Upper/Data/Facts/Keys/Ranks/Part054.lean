import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 17 of 128, ranks 70989 to 72348. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_017_2 : joinScan keyJoint noMark 70989 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_017_3 : joinScan keyJoint noMark 71669 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

end PriceKey
