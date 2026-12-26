import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 120 of 128, ranks 491459 to 493116. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_120_0 : joinScan keyJoint noMark 491459 (((pieceAt 120).plan.drop 0).take 7) = some 737 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_120_1 : joinScan keyJoint noMark 492340 (((pieceAt 120).plan.drop 7).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
