import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 123 of 128, ranks 503737 to 505154. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_123_0 : joinScan keyJoint noMark 503737 (((pieceAt 123).plan.drop 0).take 69) = some 650 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_123_1 : joinScan keyJoint noMark 504458 (((pieceAt 123).plan.drop 69).take 68) = some 629 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
