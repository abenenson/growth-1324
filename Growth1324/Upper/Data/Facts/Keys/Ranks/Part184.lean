import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 60 of 128, ranks 245739 to 247106. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_060_0 : joinScan keyJoint noMark 245739 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_060_1 : joinScan keyJoint noMark 246419 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
