import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 116 of 128, ranks 475086 to 476454. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_116_0 : joinScan keyJoint noMark 475086 [⟨0,102⟩] = some 665 := by
  rw [key_quick]
  decide +kernel

theorem key_116_1 : joinScan keyJoint noMark 475902 [⟨0,34⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,6⟩] = some 478 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
