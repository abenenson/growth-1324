import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 19 of 128, ranks 77813 to 79180. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_019_0 : joinScan keyJoint noMark 77813 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_019_1 : joinScan keyJoint noMark 78493 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
