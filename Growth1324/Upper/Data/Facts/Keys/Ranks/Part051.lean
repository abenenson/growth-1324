import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 16 of 128, ranks 66893 to 68252. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_016_2 : joinScan keyJoint noMark 66893 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_016_3 : joinScan keyJoint noMark 67573 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

end PriceKey
