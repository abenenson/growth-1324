import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 98 of 128, ranks 402747 to 404106. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_098_2 : joinScan keyJoint noMark 402747 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_098_3 : joinScan keyJoint noMark 403427 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

end PriceKey
