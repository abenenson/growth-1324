import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 14 of 128, ranks 57333 to 58700. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_014_0 : joinScan keyJoint noMark 57333 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_014_1 : joinScan keyJoint noMark 58013 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
