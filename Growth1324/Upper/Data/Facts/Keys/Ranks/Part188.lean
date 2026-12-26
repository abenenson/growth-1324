import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 61 of 128, ranks 251203 to 252562. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_061_2 : joinScan keyJoint noMark 251203 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_061_3 : joinScan keyJoint noMark 251883 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
