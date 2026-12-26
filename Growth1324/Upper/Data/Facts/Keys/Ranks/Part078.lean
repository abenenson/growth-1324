import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 25 of 128, ranks 103751 to 105110. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_025_2 : joinScan keyJoint noMark 103751 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_025_3 : joinScan keyJoint noMark 104431 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
