import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 67 of 128, ranks 275779 to 277138. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_067_2 : joinScan keyJoint noMark 275779 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_067_3 : joinScan keyJoint noMark 276459 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
