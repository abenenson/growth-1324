import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 109 of 128, ranks 447797 to 449156. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_109_2 : joinScan keyJoint noMark 447797 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_109_3 : joinScan keyJoint noMark 448477 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
