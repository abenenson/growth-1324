import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 13 of 128, ranks 54605 to 55964. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_013_2 : joinScan keyJoint noMark 54605 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_013_3 : joinScan keyJoint noMark 55285 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
