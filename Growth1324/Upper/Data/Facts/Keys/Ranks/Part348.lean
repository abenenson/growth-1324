import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 114 of 128, ranks 468524 to 469892. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_114_2 : joinScan keyJoint noMark 468524 [⟨0,101⟩,⟨1,0⟩] = some 673 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_114_3 : joinScan keyJoint noMark 469333 [⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,41⟩] = some 456 := by
  rw [key_quick]
  decide +kernel

end PriceKey
