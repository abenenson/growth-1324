import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 89 of 128, ranks 364523 to 365890. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_089_0 : joinScan keyJoint noMark 364523 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_089_1 : joinScan keyJoint noMark 365203 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

end PriceKey
