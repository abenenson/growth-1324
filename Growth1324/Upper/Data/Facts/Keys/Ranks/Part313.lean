import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 103 of 128, ranks 421859 to 423226. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_103_0 : joinScan keyJoint noMark 421859 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_103_1 : joinScan keyJoint noMark 422539 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
