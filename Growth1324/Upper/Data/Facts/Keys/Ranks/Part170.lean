import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 55 of 128, ranks 226627 to 227986. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_055_2 : joinScan keyJoint noMark 226627 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_055_3 : joinScan keyJoint noMark 227307 [⟨0,85⟩] = some 273 := by
  rw [key_quick]
  decide +kernel

end PriceKey
