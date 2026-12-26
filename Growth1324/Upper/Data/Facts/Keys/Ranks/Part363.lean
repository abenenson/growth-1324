import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 119 of 128, ranks 489232 to 490199. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_119_2 : joinScan keyJoint noMark 489232 (((pieceAt 119).plan.drop 13).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_119_3 : joinScan keyJoint noMark 490009 (((pieceAt 119).plan.drop 19).take 5) = some 163 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
