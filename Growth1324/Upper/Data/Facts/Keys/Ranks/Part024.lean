import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 7 of 128, ranks 30029 to 31388. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_007_2 : joinScan keyJoint noMark 30029 [⟨0,85⟩] = some 581 := by
  rw [key_quick]
  decide +kernel

theorem key_007_3 : joinScan keyJoint noMark 30709 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
