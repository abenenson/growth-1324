import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 68 of 128, ranks 278507 to 279874. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_068_0 : joinScan keyJoint noMark 278507 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_068_1 : joinScan keyJoint noMark 279187 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
