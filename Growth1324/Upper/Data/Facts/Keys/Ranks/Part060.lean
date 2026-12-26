import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 19 of 128, ranks 79181 to 80540. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_019_2 : joinScan keyJoint noMark 79181 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_019_3 : joinScan keyJoint noMark 79861 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
