import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 88 of 128, ranks 360427 to 361794. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_088_0 : joinScan keyJoint noMark 360427 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_088_1 : joinScan keyJoint noMark 361107 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
