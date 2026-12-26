import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 69 of 128, ranks 282603 to 283970. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_069_0 : joinScan keyJoint noMark 282603 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_069_1 : joinScan keyJoint noMark 283283 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
