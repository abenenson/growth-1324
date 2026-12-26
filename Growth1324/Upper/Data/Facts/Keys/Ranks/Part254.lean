import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 83 of 128, ranks 341315 to 342674. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_083_2 : joinScan keyJoint noMark 341315 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_083_3 : joinScan keyJoint noMark 341995 [⟨0,85⟩] = some 301 := by
  rw [key_quick]
  decide +kernel

end PriceKey
