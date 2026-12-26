import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 70 of 128, ranks 288067 to 289426. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_070_2 : joinScan keyJoint noMark 288067 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_070_3 : joinScan keyJoint noMark 288747 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
