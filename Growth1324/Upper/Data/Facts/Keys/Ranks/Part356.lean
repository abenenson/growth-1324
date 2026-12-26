import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 117 of 128, ranks 479179 to 480423. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_117_0 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨32,0⟩] = some 559 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_117_1 : joinScan keyJoint noMark 479818 [⟨10,68⟩,⟨52,0⟩] = some 503 := by
  rw [key_quick]
  decide +kernel

end PriceKey
