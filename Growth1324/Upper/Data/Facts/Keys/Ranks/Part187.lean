import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 61 of 128, ranks 249835 to 251202. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_061_0 : joinScan keyJoint noMark 249835 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_061_1 : joinScan keyJoint noMark 250515 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
