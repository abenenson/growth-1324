import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 126 of 128, ranks 517048 to 518072. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_126_4 : joinScan keyJoint noMark 517048 (((pieceAt 126).plan.drop 1024).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_5 : joinScan keyJoint noMark 517304 (((pieceAt 126).plan.drop 1280).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_6 : joinScan keyJoint noMark 517560 (((pieceAt 126).plan.drop 1536).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_7 : joinScan keyJoint noMark 517816 (((pieceAt 126).plan.drop 1792).take 257) = some 257 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
