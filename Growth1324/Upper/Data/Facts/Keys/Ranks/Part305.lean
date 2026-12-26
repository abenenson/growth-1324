import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 100 of 128, ranks 410939 to 412298. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_100_2 : joinScan keyJoint noMark 410939 [⟨0,85⟩] = some 462 := by
  rw [key_quick]
  decide +kernel

theorem key_100_3 : joinScan keyJoint noMark 411619 [⟨0,85⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

end PriceKey
