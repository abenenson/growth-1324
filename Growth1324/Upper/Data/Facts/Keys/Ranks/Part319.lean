import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 105 of 128, ranks 430051 to 431418. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_105_0 : joinScan keyJoint noMark 430051 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_105_1 : joinScan keyJoint noMark 430731 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
