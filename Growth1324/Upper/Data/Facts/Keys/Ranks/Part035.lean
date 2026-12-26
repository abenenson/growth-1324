import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 11 of 128, ranks 45045 to 46412. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_011_0 : joinScan keyJoint noMark 45045 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_011_1 : joinScan keyJoint noMark 45725 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
