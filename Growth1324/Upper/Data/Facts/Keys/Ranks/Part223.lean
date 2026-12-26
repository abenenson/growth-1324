import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 73 of 128, ranks 298987 to 300354. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_073_0 : joinScan keyJoint noMark 298987 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_073_1 : joinScan keyJoint noMark 299667 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
