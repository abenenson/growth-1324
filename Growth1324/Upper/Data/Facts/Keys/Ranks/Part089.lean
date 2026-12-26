import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 29 of 128, ranks 118765 to 120132. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_029_0 : joinScan keyJoint noMark 118765 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_029_1 : joinScan keyJoint noMark 119445 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

end PriceKey
