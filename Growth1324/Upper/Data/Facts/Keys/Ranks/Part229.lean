import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 75 of 128, ranks 307179 to 308546. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_075_0 : joinScan keyJoint noMark 307179 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_075_1 : joinScan keyJoint noMark 307859 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
