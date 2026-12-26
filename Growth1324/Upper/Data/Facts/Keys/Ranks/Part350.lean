import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 115 of 128, ranks 470993 to 472616. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_115_0 : joinScan keyJoint noMark 470993 [⟨0,102⟩] = some 623 := by
  rw [key_quick]
  decide +kernel

theorem key_115_1 : joinScan keyJoint noMark 471809 [⟨0,101⟩] = some 672 := by
  rw [key_quick]
  decide +kernel

end PriceKey
