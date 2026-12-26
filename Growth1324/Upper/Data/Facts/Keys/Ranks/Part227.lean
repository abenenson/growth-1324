import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 74 of 128, ranks 304451 to 305810. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_074_2 : joinScan keyJoint noMark 304451 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_074_3 : joinScan keyJoint noMark 305131 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
