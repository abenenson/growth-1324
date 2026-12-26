import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 113 of 128, ranks 462807 to 464430. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_113_0 : joinScan keyJoint noMark 462807 [⟨0,102⟩] = some 679 := by
  rw [key_quick]
  decide +kernel

theorem key_113_1 : joinScan keyJoint noMark 463623 [⟨0,101⟩] = some 609 := by
  rw [key_quick]
  decide +kernel

end PriceKey
