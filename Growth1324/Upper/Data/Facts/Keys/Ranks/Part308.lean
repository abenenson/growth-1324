import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 101 of 128, ranks 415035 to 416394. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_101_2 : joinScan keyJoint noMark 415035 [⟨0,85⟩] = some 329 := by
  rw [key_quick]
  decide +kernel

theorem key_101_3 : joinScan keyJoint noMark 415715 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
