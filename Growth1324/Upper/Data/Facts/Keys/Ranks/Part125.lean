import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 40 of 128, ranks 165020 to 165499. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_040_5 : joinScan keyJoint noMark 165020 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

theorem key_040_6 : joinScan keyJoint noMark 165260 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

end PriceKey
