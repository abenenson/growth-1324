import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 5 of 128, ranks 22467 to 23254. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_005_2 : joinScan keyJoint noMark 22467 [⟨263,0⟩] = some 263 := by
  rw [key_quick]
  decide +kernel

theorem key_005_3 : joinScan keyJoint noMark 22730 [⟨262,0⟩] = some 262 := by
  rw [key_quick]
  decide +kernel

theorem key_005_4 : joinScan keyJoint noMark 22992 [⟨263,0⟩] = some 263 := by
  rw [key_quick]
  decide +kernel

end PriceKey
