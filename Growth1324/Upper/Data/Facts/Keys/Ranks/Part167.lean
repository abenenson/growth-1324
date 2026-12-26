import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 54 of 128, ranks 222531 to 223890. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_054_2 : joinScan keyJoint noMark 222531 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_054_3 : joinScan keyJoint noMark 223211 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
