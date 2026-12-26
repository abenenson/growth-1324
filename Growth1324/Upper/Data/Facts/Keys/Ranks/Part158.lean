import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 51 of 128, ranks 210243 to 211602. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_051_2 : joinScan keyJoint noMark 210243 [⟨0,85⟩] = some 252 := by
  rw [key_quick]
  decide +kernel

theorem key_051_3 : joinScan keyJoint noMark 210923 [⟨0,85⟩] = some 0 := by
  rw [key_quick]
  decide +kernel

end PriceKey
