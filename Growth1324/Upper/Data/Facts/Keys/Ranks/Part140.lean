import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 45 of 128, ranks 185667 to 187026. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_045_2 : joinScan keyJoint noMark 185667 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_045_3 : joinScan keyJoint noMark 186347 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

end PriceKey
