import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 35 of 128, ranks 144709 to 146068. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_035_2 : joinScan keyJoint noMark 144709 [⟨0,85⟩] = some 252 := by
  rw [key_quick]
  decide +kernel

theorem key_035_3 : joinScan keyJoint noMark 145389 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
