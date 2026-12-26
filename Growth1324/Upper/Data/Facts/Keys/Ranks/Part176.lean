import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 57 of 128, ranks 234819 to 236178. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_057_2 : joinScan keyJoint noMark 234819 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_057_3 : joinScan keyJoint noMark 235499 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
