import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 25 of 128, ranks 102383 to 103750. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_025_0 : joinScan keyJoint noMark 102383 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_025_1 : joinScan keyJoint noMark 103063 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

end PriceKey
