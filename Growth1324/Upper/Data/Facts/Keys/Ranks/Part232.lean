import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 76 of 128, ranks 311275 to 312642. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_076_0 : joinScan keyJoint noMark 311275 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_076_1 : joinScan keyJoint noMark 311955 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
