import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 41 of 128, ranks 169283 to 170642. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_041_2 : joinScan keyJoint noMark 169283 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_041_3 : joinScan keyJoint noMark 169963 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
