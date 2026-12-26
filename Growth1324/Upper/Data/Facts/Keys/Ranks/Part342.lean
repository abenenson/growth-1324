import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 112 of 128, ranks 460079 to 461438. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_112_2 : joinScan keyJoint noMark 460079 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_112_3 : joinScan keyJoint noMark 460759 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
