import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 83 of 128, ranks 339947 to 341314. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_083_0 : joinScan keyJoint noMark 339947 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_083_1 : joinScan keyJoint noMark 340627 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
