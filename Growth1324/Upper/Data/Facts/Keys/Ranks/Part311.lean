import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 102 of 128, ranks 419131 to 420490. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_102_2 : joinScan keyJoint noMark 419131 [⟨0,85⟩] = some 553 := by
  rw [key_quick]
  decide +kernel

theorem key_102_3 : joinScan keyJoint noMark 419811 [⟨0,85⟩] = some 546 := by
  rw [key_quick]
  decide +kernel

end PriceKey
