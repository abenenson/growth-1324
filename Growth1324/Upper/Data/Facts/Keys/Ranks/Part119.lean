import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 39 of 128, ranks 159725 to 161472. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_039_0 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨19,0⟩] = some 1076 := by
  rw [key_quick]
  decide +kernel

theorem key_039_1 : joinScan keyJoint noMark 160952 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_2 : joinScan keyJoint noMark 161213 [⟨260,0⟩] = some 260 := by
  rw [key_quick]
  decide +kernel

end PriceKey
