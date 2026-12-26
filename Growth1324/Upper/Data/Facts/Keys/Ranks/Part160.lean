import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 52 of 128, ranks 212971 to 214338. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_052_0 : joinScan keyJoint noMark 212971 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_052_1 : joinScan keyJoint noMark 213651 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

end PriceKey
