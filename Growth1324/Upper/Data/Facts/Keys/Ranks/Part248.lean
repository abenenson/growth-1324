import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 81 of 128, ranks 333123 to 334482. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_081_2 : joinScan keyJoint noMark 333123 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_081_3 : joinScan keyJoint noMark 333803 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

end PriceKey
