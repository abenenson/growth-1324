import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 99 of 128, ranks 405475 to 406842. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_099_0 : joinScan keyJoint noMark 405475 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_099_1 : joinScan keyJoint noMark 406155 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
