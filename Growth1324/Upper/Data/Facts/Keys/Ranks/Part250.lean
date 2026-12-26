import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 82 of 128, ranks 335851 to 337218. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_082_0 : joinScan keyJoint noMark 335851 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_082_1 : joinScan keyJoint noMark 336531 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

end PriceKey
