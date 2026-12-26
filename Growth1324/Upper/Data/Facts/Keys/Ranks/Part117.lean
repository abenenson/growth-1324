import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 38 of 128, ranks 156997 to 158356. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_038_2 : joinScan keyJoint noMark 156997 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_038_3 : joinScan keyJoint noMark 157677 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

end PriceKey
