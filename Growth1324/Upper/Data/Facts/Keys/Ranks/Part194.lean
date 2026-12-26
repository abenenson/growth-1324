import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 63 of 128, ranks 259395 to 260754. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_063_2 : joinScan keyJoint noMark 259395 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_063_3 : joinScan keyJoint noMark 260075 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
