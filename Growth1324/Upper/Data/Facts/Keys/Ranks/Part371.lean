import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 122 of 128, ranks 499641 to 501192. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_122_0 : joinScan keyJoint noMark 499641 (((pieceAt 122).plan.drop 0).take 21) = some 673 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_122_1 : joinScan keyJoint noMark 500429 (((pieceAt 122).plan.drop 21).take 20) = some 652 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
