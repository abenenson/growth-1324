import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 70 of 128, ranks 286699 to 288066. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_070_0 : joinScan keyJoint noMark 286699 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_070_1 : joinScan keyJoint noMark 287379 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
