import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 123 of 128, ranks 505155 to 506550. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_123_2 : joinScan keyJoint noMark 505155 (((pieceAt 123).plan.drop 137).take 69) = some 630 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_123_3 : joinScan keyJoint noMark 505853 (((pieceAt 123).plan.drop 206).take 69) = some 630 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
