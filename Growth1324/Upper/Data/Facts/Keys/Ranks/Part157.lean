import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 51 of 128, ranks 208875 to 210242. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_051_0 : joinScan keyJoint noMark 208875 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_051_1 : joinScan keyJoint noMark 209555 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

end PriceKey
