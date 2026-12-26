import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 121 of 128, ranks 495549 to 496949. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_121_0 : joinScan keyJoint noMark 495549 (((pieceAt 121).plan.drop 0).take 21) = some 708 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_121_1 : joinScan keyJoint noMark 496377 (((pieceAt 121).plan.drop 21).take 15) = some 489 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
