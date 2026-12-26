import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 71 of 128, ranks 290795 to 292162. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_071_0 : joinScan keyJoint noMark 290795 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_071_1 : joinScan keyJoint noMark 291475 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
