import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 126 of 128, ranks 516024 to 517047. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_126_0 : joinScan keyJoint noMark 516024 (((pieceAt 126).plan.drop 0).take 257) = some 257 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_1 : joinScan keyJoint noMark 516281 (((pieceAt 126).plan.drop 257).take 255) = some 255 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_2 : joinScan keyJoint noMark 516536 (((pieceAt 126).plan.drop 512).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_3 : joinScan keyJoint noMark 516792 (((pieceAt 126).plan.drop 768).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
