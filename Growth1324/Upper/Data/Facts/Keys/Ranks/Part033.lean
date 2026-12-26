import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 10 of 128, ranks 42317 to 43676. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_010_2 : joinScan keyJoint noMark 42317 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_010_3 : joinScan keyJoint noMark 42997 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
