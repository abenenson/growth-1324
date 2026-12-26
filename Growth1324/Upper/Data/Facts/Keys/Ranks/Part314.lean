import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 103 of 128, ranks 423227 to 424586. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_103_2 : joinScan keyJoint noMark 423227 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_103_3 : joinScan keyJoint noMark 423907 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
