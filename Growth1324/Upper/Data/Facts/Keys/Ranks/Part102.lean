import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 33 of 128, ranks 136517 to 137876. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_033_2 : joinScan keyJoint noMark 136517 [⟨0,85⟩] = some 413 := by
  rw [key_quick]
  decide +kernel

theorem key_033_3 : joinScan keyJoint noMark 137197 [⟨0,85⟩] = some 490 := by
  rw [key_quick]
  decide +kernel

end PriceKey
