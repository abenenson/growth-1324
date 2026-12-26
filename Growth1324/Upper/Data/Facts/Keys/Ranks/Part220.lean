import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 72 of 128, ranks 294891 to 296258. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_072_0 : joinScan keyJoint noMark 294891 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_072_1 : joinScan keyJoint noMark 295571 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
