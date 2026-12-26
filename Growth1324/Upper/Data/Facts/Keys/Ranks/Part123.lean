import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 40 of 128, ranks 163821 to 164300. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_040_0 : joinScan keyJoint noMark 163821 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

theorem key_040_1 : joinScan keyJoint noMark 164061 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

end PriceKey
