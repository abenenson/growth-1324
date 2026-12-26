import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 96 of 128, ranks 394555 to 395914. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_096_2 : joinScan keyJoint noMark 394555 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_096_3 : joinScan keyJoint noMark 395235 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
