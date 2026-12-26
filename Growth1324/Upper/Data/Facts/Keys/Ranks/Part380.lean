import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 125 of 128, ranks 511928 to 512982. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_125_0 : joinScan keyJoint noMark 511928 (((pieceAt 125).plan.drop 0).take 136) = some 502 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_1 : joinScan keyJoint noMark 512476 (((pieceAt 125).plan.drop 136).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_2 : joinScan keyJoint noMark 512730 (((pieceAt 125).plan.drop 390).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
