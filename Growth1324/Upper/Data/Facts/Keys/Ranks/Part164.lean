import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 53 of 128, ranks 218435 to 219794. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_053_2 : joinScan keyJoint noMark 218435 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_053_3 : joinScan keyJoint noMark 219115 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
