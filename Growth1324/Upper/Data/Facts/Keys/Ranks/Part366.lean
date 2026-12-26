import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 120 of 128, ranks 493117 to 494287. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_120_2 : joinScan keyJoint noMark 493117 (((pieceAt 120).plan.drop 13).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_120_3 : joinScan keyJoint noMark 493894 (((pieceAt 120).plan.drop 19).take 13) = some 337 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
