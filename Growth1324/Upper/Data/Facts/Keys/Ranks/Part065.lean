import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 21 of 128, ranks 86005 to 87372. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_021_0 : joinScan keyJoint noMark 86005 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_021_1 : joinScan keyJoint noMark 86685 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
