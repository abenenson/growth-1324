import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 45 of 128, ranks 184299 to 185666. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_045_0 : joinScan keyJoint noMark 184299 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_045_1 : joinScan keyJoint noMark 184979 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
