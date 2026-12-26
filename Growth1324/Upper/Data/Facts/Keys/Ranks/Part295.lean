import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 97 of 128, ranks 397283 to 398650. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_097_0 : joinScan keyJoint noMark 397283 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_097_1 : joinScan keyJoint noMark 397963 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

end PriceKey
