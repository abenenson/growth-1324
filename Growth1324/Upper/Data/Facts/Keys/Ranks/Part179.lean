import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 58 of 128, ranks 238915 to 240274. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_058_2 : joinScan keyJoint noMark 238915 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_058_3 : joinScan keyJoint noMark 239595 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
