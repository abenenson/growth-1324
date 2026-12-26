import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 9 of 128, ranks 38221 to 39580. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_009_2 : joinScan keyJoint noMark 38221 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_009_3 : joinScan keyJoint noMark 38901 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
