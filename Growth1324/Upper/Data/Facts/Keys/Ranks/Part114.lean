import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 37 of 128, ranks 152901 to 154260. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_037_2 : joinScan keyJoint noMark 152901 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_037_3 : joinScan keyJoint noMark 153581 [⟨0,85⟩] = some 301 := by
  rw [key_quick]
  decide +kernel

end PriceKey
