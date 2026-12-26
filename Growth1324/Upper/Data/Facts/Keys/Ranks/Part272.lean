import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 89 of 128, ranks 365891 to 367250. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_089_2 : joinScan keyJoint noMark 365891 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_089_3 : joinScan keyJoint noMark 366571 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
