import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 40 of 128, ranks 164301 to 165019. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_040_2 : joinScan keyJoint noMark 164301 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

theorem key_040_3 : joinScan keyJoint noMark 164541 [⟨240,0⟩] = some 240 := by
  rw [key_quick]
  decide +kernel

theorem key_040_4 : joinScan keyJoint noMark 164781 [⟨239,0⟩] = some 239 := by
  rw [key_quick]
  decide +kernel

end PriceKey
