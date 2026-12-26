import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 55 of 128, ranks 225259 to 226626. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_055_0 : joinScan keyJoint noMark 225259 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_055_1 : joinScan keyJoint noMark 225939 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
