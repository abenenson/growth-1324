import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 125 of 128, ranks 513997 to 515010. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_125_7 : joinScan keyJoint noMark 513997 (((pieceAt 125).plan.drop 1657).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_8 : joinScan keyJoint noMark 514250 (((pieceAt 125).plan.drop 1910).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_9 : joinScan keyJoint noMark 514504 (((pieceAt 125).plan.drop 2164).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_10 : joinScan keyJoint noMark 514757 (((pieceAt 125).plan.drop 2417).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
