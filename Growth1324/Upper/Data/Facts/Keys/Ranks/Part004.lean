import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 1 of 128, ranks 5444 to 6179. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_001_2 : joinScan keyJoint noMark 5444 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

theorem key_001_3 : joinScan keyJoint noMark 5689 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_001_4 : joinScan keyJoint noMark 5935 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

end PriceKey
