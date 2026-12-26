import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 115 of 128, ranks 472617 to 473620. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_115_2 : joinScan keyJoint noMark 472617 [⟨0,17⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,23⟩] = some 464 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_115_3 : joinScan keyJoint noMark 473170 [⟨0,45⟩,⟨91,0⟩] = some 392 := by
  rw [key_quick]
  decide +kernel

end PriceKey
