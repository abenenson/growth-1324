import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 122 of 128, ranks 501193 to 502542. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_122_2 : joinScan keyJoint noMark 501193 (((pieceAt 122).plan.drop 41).take 20) = some 652 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_122_3 : joinScan keyJoint noMark 501957 (((pieceAt 122).plan.drop 61).take 59) = some 529 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
