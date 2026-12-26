import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 23 of 128, ranks 95821 to 97355. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_023_2 : joinScan keyJoint noMark 95821 [⟨0,102⟩] = some 714 := by
  rw [key_quick]
  decide +kernel

theorem key_023_3 : joinScan keyJoint noMark 96637 [⟨0,79⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,4⟩] = some 625 := by
  rw [key_quick]
  decide +kernel

end PriceKey
