import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 64 of 128, ranks 263491 to 264850. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_064_2 : joinScan keyJoint noMark 263491 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_064_3 : joinScan keyJoint noMark 264171 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
