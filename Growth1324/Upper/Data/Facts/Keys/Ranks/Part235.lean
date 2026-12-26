import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 77 of 128, ranks 315371 to 316738. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_077_0 : joinScan keyJoint noMark 315371 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_077_1 : joinScan keyJoint noMark 316051 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

end PriceKey
