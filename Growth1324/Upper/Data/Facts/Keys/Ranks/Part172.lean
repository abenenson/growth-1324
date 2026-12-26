import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 56 of 128, ranks 229355 to 230722. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_056_0 : joinScan keyJoint noMark 229355 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_056_1 : joinScan keyJoint noMark 230035 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

end PriceKey
