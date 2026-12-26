import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 90 of 128, ranks 368619 to 369986. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_090_0 : joinScan keyJoint noMark 368619 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_090_1 : joinScan keyJoint noMark 369299 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
