import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 99 of 128, ranks 406843 to 408202. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_099_2 : joinScan keyJoint noMark 406843 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_099_3 : joinScan keyJoint noMark 407523 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
