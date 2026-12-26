import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 76 of 128, ranks 312643 to 314002. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_076_2 : joinScan keyJoint noMark 312643 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_076_3 : joinScan keyJoint noMark 313323 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
