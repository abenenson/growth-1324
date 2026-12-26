import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 0 of 128, ranks 0 to 1226. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_000_0 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨113,0⟩] = some 359 := by
  rw [key_quick]
  decide +kernel

theorem key_000_1 : joinScan keyJoint noMark 393 [⟨19,96⟩,⟨47,0⟩] = some 696 := by
  rw [key_quick]
  decide +kernel

end PriceKey
