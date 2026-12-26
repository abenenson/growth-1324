import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 62 of 128, ranks 255299 to 256658. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_062_2 : joinScan keyJoint noMark 255299 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_062_3 : joinScan keyJoint noMark 255979 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
