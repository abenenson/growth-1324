import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 126 of 128, ranks 518073 to 519096. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_126_8 : joinScan keyJoint noMark 518073 (((pieceAt 126).plan.drop 2049).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_9 : joinScan keyJoint noMark 518329 (((pieceAt 126).plan.drop 2305).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_10 : joinScan keyJoint noMark 518585 (((pieceAt 126).plan.drop 2561).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_11 : joinScan keyJoint noMark 518841 (((pieceAt 126).plan.drop 2817).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
