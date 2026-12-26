import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 121 of 128, ranks 496950 to 498298. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_121_2 : joinScan keyJoint noMark 496950 (((pieceAt 121).plan.drop 36).take 20) = some 652 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_121_3 : joinScan keyJoint noMark 497714 (((pieceAt 121).plan.drop 56).take 18) = some 500 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
