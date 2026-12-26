import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 67 of 128, ranks 274411 to 275778. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_067_0 : joinScan keyJoint noMark 274411 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_067_1 : joinScan keyJoint noMark 275091 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
