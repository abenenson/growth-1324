import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 27 of 128, ranks 112109 to 112844. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_027_2 : joinScan keyJoint noMark 112109 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

theorem key_027_3 : joinScan keyJoint noMark 112354 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_027_4 : joinScan keyJoint noMark 112600 [⟨245,0⟩] = some 245 := by
  rw [key_quick]
  decide +kernel

end PriceKey
