import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 75 of 128, ranks 308547 to 309906. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_075_2 : joinScan keyJoint noMark 308547 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_075_3 : joinScan keyJoint noMark 309227 [⟨0,85⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

end PriceKey
