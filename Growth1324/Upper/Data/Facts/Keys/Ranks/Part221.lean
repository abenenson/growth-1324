import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 72 of 128, ranks 296259 to 297618. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_072_2 : joinScan keyJoint noMark 296259 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_072_3 : joinScan keyJoint noMark 296939 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
