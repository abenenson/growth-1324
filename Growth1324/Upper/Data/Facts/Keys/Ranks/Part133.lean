import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 43 of 128, ranks 176107 to 177474. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_043_0 : joinScan keyJoint noMark 176107 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_043_1 : joinScan keyJoint noMark 176787 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
