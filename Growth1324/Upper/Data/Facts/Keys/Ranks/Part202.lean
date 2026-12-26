import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 66 of 128, ranks 270315 to 271682. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_066_0 : joinScan keyJoint noMark 270315 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_066_1 : joinScan keyJoint noMark 270995 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

end PriceKey
