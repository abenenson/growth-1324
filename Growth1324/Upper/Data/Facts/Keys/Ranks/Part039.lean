import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 12 of 128, ranks 50509 to 51868. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_012_2 : joinScan keyJoint noMark 50509 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_012_3 : joinScan keyJoint noMark 51189 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
