import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 37 of 128, ranks 151533 to 152900. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_037_0 : joinScan keyJoint noMark 151533 [⟨0,85⟩] = some 574 := by
  rw [key_quick]
  decide +kernel

theorem key_037_1 : joinScan keyJoint noMark 152213 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
