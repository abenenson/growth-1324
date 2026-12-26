import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore

/-! Key piece 91 of 128, ranks 372715 to 374039. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_091_0 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,31⟩] = some 674 := by
  rw [key_quick]
  decide +kernel

theorem key_091_1 : joinScan keyJoint noMark 373508 [⟨0,37⟩,⟨132,13⟩] = some 468 := by
  rw [key_quick]
  decide +kernel

end PriceKey
