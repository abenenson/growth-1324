import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 71 of 128, ranks 292163 to 293522. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_071_2 : joinScan keyJoint noMark 292163 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_071_3 : joinScan keyJoint noMark 292843 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

end PriceKey
