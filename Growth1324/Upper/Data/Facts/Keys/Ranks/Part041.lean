import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 13 of 128, ranks 53237 to 54604. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_013_0 : joinScan keyJoint noMark 53237 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_013_1 : joinScan keyJoint noMark 53917 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
