import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 30 of 128, ranks 124229 to 125588. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_030_2 : joinScan keyJoint noMark 124229 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_030_3 : joinScan keyJoint noMark 124909 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
