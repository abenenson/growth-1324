import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 112 of 128, ranks 458711 to 460078. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_112_0 : joinScan keyJoint noMark 458711 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_112_1 : joinScan keyJoint noMark 459391 [⟨0,86⟩] = some 539 := by
  rw [key_quick]
  decide +kernel

end PriceKey
