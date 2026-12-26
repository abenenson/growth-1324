import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 50 of 128, ranks 204779 to 206146. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_050_0 : joinScan keyJoint noMark 204779 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_050_1 : joinScan keyJoint noMark 205459 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
