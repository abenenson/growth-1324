import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 39 of 128, ranks 161473 to 162255. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_039_3 : joinScan keyJoint noMark 161473 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_4 : joinScan keyJoint noMark 161734 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_5 : joinScan keyJoint noMark 161995 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

end PriceKey
