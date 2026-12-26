import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 30 of 128, ranks 122861 to 124228. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_030_0 : joinScan keyJoint noMark 122861 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_030_1 : joinScan keyJoint noMark 123541 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
