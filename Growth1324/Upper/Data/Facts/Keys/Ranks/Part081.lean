import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 26 of 128, ranks 107847 to 109206. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_026_2 : joinScan keyJoint noMark 107847 [⟨0,85⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_026_3 : joinScan keyJoint noMark 108527 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
