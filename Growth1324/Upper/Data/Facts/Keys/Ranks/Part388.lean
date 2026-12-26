import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 127 of 128, ranks 520120 to 520145. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_127_0 : joinScan keyJoint noMark 520120 (((pieceAt 127).plan.drop 0).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_127_1 : joinScan keyJoint noMark 520133 (((pieceAt 127).plan.drop 13).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
