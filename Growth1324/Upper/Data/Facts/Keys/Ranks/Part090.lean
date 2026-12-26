import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 29 of 128, ranks 120133 to 121492. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_029_2 : joinScan keyJoint noMark 120133 [⟨0,85⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_029_3 : joinScan keyJoint noMark 120813 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
