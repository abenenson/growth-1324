import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 119 of 128, ranks 487366 to 489231. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_119_0 : joinScan keyJoint noMark 487366 (((pieceAt 119).plan.drop 0).take 7) = some 905 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_119_1 : joinScan keyJoint noMark 488455 (((pieceAt 119).plan.drop 7).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
