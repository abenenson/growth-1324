import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 39 of 128, ranks 162256 to 163037. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_039_6 : joinScan keyJoint noMark 162256 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_7 : joinScan keyJoint noMark 162517 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_8 : joinScan keyJoint noMark 162778 [⟨260,0⟩] = some 260 := by
  rw [key_quick]
  decide +kernel

end PriceKey
