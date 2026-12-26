import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 94 of 128, ranks 384997 to 387444. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_094_0 : joinScan keyJoint noMark 384997 [⟨0,153⟩] = some 973 := by
  rw [key_quick]
  decide +kernel

theorem key_094_1 : joinScan keyJoint noMark 386221 [⟨0,153⟩] = some 1071 := by
  rw [key_quick]
  decide +kernel

end PriceKey
