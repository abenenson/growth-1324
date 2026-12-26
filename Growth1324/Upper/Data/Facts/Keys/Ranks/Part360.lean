import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 118 of 128, ranks 484761 to 486123. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_118_2 : joinScan keyJoint noMark 484761 (((pieceAt 118).plan.drop 12).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_118_3 : joinScan keyJoint noMark 485538 (((pieceAt 118).plan.drop 18).take 1) = some 483 := by
  rw [key_quick]
  decide +kernel

end PriceKey
