import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 98 of 128, ranks 401379 to 402746. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_098_0 : joinScan keyJoint noMark 401379 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_098_1 : joinScan keyJoint noMark 402059 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
