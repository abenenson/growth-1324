import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 118 of 128, ranks 483273 to 484760. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_118_0 : joinScan keyJoint noMark 483273 (((pieceAt 118).plan.drop 0).take 7) = some 1066 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_118_1 : joinScan keyJoint noMark 484570 (((pieceAt 118).plan.drop 7).take 5) = some 163 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
