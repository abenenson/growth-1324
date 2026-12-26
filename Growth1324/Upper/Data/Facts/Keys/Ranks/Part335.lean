import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 110 of 128, ranks 450525 to 451893. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_110_0 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨2,0⟩] = some 692 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_110_1 : joinScan keyJoint noMark 451315 [⟨3,3⟩,⟨14,17⟩,⟨42,45⟩] = some 472 := by
  rw [key_quick]
  decide +kernel

end PriceKey
