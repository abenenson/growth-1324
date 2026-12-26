import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 66 of 128, ranks 271683 to 273042. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_066_2 : joinScan keyJoint noMark 271683 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_066_3 : joinScan keyJoint noMark 272363 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

end PriceKey
