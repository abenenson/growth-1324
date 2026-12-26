import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 105 of 128, ranks 431419 to 432778. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_105_2 : joinScan keyJoint noMark 431419 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_105_3 : joinScan keyJoint noMark 432099 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
