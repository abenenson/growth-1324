import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 44 of 128, ranks 180203 to 181570. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_044_0 : joinScan keyJoint noMark 180203 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_044_1 : joinScan keyJoint noMark 180883 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
