import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 108 of 128, ranks 442333 to 443700. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_108_0 : joinScan keyJoint noMark 442333 [⟨0,85⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_108_1 : joinScan keyJoint noMark 443013 [⟨0,86⟩] = some 441 := by
  rw [key_quick]
  decide +kernel

end PriceKey
