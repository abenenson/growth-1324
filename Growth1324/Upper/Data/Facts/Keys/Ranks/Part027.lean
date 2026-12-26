import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 8 of 128, ranks 34125 to 35484. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_008_2 : joinScan keyJoint noMark 34125 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_008_3 : joinScan keyJoint noMark 34805 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
