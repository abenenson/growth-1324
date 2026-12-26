import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 4 of 128, ranks 17743 to 19102. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_004_2 : joinScan keyJoint noMark 17743 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_004_3 : joinScan keyJoint noMark 18423 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
