import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 22 of 128, ranks 90101 to 91468. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_022_0 : joinScan keyJoint noMark 90101 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_022_1 : joinScan keyJoint noMark 90781 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
