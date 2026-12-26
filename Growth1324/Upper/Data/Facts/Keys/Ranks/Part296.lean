import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 97 of 128, ranks 398651 to 400010. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_097_2 : joinScan keyJoint noMark 398651 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_097_3 : joinScan keyJoint noMark 399331 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
