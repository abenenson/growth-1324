import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 12 of 128, ranks 49141 to 50508. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_012_0 : joinScan keyJoint noMark 49141 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_012_1 : joinScan keyJoint noMark 49821 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
