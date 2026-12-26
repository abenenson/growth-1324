import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 56 of 128, ranks 230723 to 232082. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_056_2 : joinScan keyJoint noMark 230723 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_056_3 : joinScan keyJoint noMark 231403 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
