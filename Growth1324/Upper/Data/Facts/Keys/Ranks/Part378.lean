import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 124 of 128, ranks 508864 to 510399. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_124_2 : joinScan keyJoint noMark 508864 (((pieceAt 124).plan.drop 257).take 128) = some 464 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_3 : joinScan keyJoint noMark 509370 (((pieceAt 124).plan.drop 385).take 127) = some 471 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_4 : joinScan keyJoint noMark 509884 (((pieceAt 124).plan.drop 512).take 129) = some 473 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
