import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 125 of 128, ranks 512983 to 513996. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_125_3 : joinScan keyJoint noMark 512983 (((pieceAt 125).plan.drop 643).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_4 : joinScan keyJoint noMark 513237 (((pieceAt 125).plan.drop 897).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_5 : joinScan keyJoint noMark 513490 (((pieceAt 125).plan.drop 1150).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_6 : joinScan keyJoint noMark 513743 (((pieceAt 125).plan.drop 1403).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
