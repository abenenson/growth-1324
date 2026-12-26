import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 3 of 128, ranks 13647 to 15006. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_003_2 : joinScan keyJoint noMark 13647 [⟨0,85⟩] = some 581 := by
  rw [key_quick]
  decide +kernel

theorem key_003_3 : joinScan keyJoint noMark 14327 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
