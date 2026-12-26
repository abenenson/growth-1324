import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 31 of 128, ranks 128325 to 129684. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_031_2 : joinScan keyJoint noMark 128325 [⟨0,85⟩] = some 280 := by
  rw [key_quick]
  decide +kernel

theorem key_031_3 : joinScan keyJoint noMark 129005 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
