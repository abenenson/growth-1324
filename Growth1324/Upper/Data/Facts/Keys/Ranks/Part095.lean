import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 31 of 128, ranks 126957 to 128324. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_031_0 : joinScan keyJoint noMark 126957 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_031_1 : joinScan keyJoint noMark 127637 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
