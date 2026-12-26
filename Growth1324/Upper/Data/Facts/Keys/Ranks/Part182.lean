import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 59 of 128, ranks 243011 to 244370. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_059_2 : joinScan keyJoint noMark 243011 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_059_3 : joinScan keyJoint noMark 243691 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
