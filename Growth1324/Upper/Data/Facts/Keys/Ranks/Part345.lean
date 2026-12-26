import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 113 of 128, ranks 464431 to 465965. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_113_2 : joinScan keyJoint noMark 464431 [⟨0,102⟩] = some 714 := by
  rw [key_quick]
  decide +kernel

theorem key_113_3 : joinScan keyJoint noMark 465247 [⟨0,83⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,0⟩] = some 632 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
