import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 114 of 128, ranks 466900 to 468523. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_114_0 : joinScan keyJoint noMark 466900 [⟨0,102⟩] = some 574 := by
  rw [key_quick]
  decide +kernel

theorem key_114_1 : joinScan keyJoint noMark 467716 [⟨0,101⟩] = some 637 := by
  rw [key_quick]
  decide +kernel

end PriceKey
