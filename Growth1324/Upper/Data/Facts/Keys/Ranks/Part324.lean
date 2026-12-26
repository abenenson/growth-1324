import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 106 of 128, ranks 436587 to 437139. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_106_3 : joinScan keyJoint noMark 436587 [⟨0,13⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,27⟩] = some 464 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
