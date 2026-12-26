import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 15 of 128, ranks 62797 to 64156. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_015_2 : joinScan keyJoint noMark 62797 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_015_3 : joinScan keyJoint noMark 63477 [⟨0,85⟩] = some 413 := by
  rw [key_quick]
  decide +kernel

end PriceKey
