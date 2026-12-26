import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 104 of 128, ranks 425955 to 427322. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_104_0 : joinScan keyJoint noMark 425955 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_104_1 : joinScan keyJoint noMark 426635 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

end PriceKey
