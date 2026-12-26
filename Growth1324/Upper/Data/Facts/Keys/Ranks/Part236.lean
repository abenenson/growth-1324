import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 77 of 128, ranks 316739 to 318098. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_077_2 : joinScan keyJoint noMark 316739 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_077_3 : joinScan keyJoint noMark 317419 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

end PriceKey
