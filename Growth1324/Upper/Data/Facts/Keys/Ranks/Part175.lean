import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 57 of 128, ranks 233451 to 234818. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_057_0 : joinScan keyJoint noMark 233451 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_057_1 : joinScan keyJoint noMark 234131 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
