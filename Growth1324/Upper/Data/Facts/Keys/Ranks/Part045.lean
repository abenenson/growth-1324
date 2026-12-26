import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 14 of 128, ranks 58701 to 60060. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_014_2 : joinScan keyJoint noMark 58701 [⟨0,85⟩] = some 553 := by
  rw [key_quick]
  decide +kernel

theorem key_014_3 : joinScan keyJoint noMark 59381 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
