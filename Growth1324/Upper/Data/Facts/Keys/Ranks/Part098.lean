import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 32 of 128, ranks 131053 to 132420. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_032_0 : joinScan keyJoint noMark 131053 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_032_1 : joinScan keyJoint noMark 131733 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
