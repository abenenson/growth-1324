import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers

/-! Key piece 124 of 128, ranks 507833 to 508863. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_124_0 : joinScan keyJoint noMark 507833 (((pieceAt 124).plan.drop 0).take 128) = some 472 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_1 : joinScan keyJoint noMark 508348 (((pieceAt 124).plan.drop 128).take 129) = some 473 := by
  rw [key_quick,scan_quick]
  decide +kernel

end PriceKey
