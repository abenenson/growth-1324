import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 96 of 128, ranks 393187 to 394554. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_096_0 : joinScan keyJoint noMark 393187 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_096_1 : joinScan keyJoint noMark 393867 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

end PriceKey
