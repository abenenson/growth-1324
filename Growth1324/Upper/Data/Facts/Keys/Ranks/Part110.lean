import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 36 of 128, ranks 147437 to 148804. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_036_0 : joinScan keyJoint noMark 147437 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_036_1 : joinScan keyJoint noMark 148117 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
