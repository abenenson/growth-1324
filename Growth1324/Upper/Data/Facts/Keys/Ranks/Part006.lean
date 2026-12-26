import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 2 of 128, ranks 8183 to 9550. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_002_0 : joinScan keyJoint noMark 8183 [⟨0,85⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_002_1 : joinScan keyJoint noMark 8863 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

end PriceKey
