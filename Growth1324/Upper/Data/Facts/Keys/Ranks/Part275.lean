import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 90 of 128, ranks 369987 to 371346. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_090_2 : joinScan keyJoint noMark 369987 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_090_3 : joinScan keyJoint noMark 370667 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
