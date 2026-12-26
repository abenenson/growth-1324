import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 102 of 128, ranks 417763 to 419130. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_102_0 : joinScan keyJoint noMark 417763 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_102_1 : joinScan keyJoint noMark 418443 [⟨0,86⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
