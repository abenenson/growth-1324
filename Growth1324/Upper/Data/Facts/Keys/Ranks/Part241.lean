import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 79 of 128, ranks 323563 to 324930. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_079_0 : joinScan keyJoint noMark 323563 [⟨0,85⟩] = some 539 := by
  rw [key_quick]
  decide +kernel

theorem key_079_1 : joinScan keyJoint noMark 324243 [⟨0,86⟩] = some 147 := by
  rw [key_quick]
  decide +kernel

end PriceKey
