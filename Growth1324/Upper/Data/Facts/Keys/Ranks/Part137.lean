import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 44 of 128, ranks 181571 to 182930. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_044_2 : joinScan keyJoint noMark 181571 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_044_3 : joinScan keyJoint noMark 182251 [⟨0,85⟩] = some 322 := by
  rw [key_quick]
  decide +kernel

end PriceKey
