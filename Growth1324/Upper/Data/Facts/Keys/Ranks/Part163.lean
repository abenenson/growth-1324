import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 53 of 128, ranks 217067 to 218434. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_053_0 : joinScan keyJoint noMark 217067 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_053_1 : joinScan keyJoint noMark 217747 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

end PriceKey
