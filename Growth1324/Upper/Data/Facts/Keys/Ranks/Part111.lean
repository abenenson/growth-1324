import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 36 of 128, ranks 148805 to 150164. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_036_2 : joinScan keyJoint noMark 148805 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_036_3 : joinScan keyJoint noMark 149485 [⟨0,85⟩] = some 560 := by
  rw [key_quick]
  decide +kernel

end PriceKey
