import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 127 of 128, ranks 520146 to 520171. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_127_2 : joinScan keyJoint noMark 520146 (((pieceAt 127).plan.drop 26).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_127_3 : joinScan keyJoint noMark 520159 (((pieceAt 127).plan.drop 39).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
