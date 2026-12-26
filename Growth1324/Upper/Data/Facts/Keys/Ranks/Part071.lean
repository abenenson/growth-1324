import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 23 of 128, ranks 94197 to 95820. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_023_0 : joinScan keyJoint noMark 94197 [⟨0,102⟩] = some 714 := by
  rw [key_quick]
  decide +kernel

theorem key_023_1 : joinScan keyJoint noMark 95013 [⟨0,101⟩] = some 707 := by
  rw [key_quick]
  decide +kernel

end PriceKey
