import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part377
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part378

/-! Key piece 124 of 128, ranks 510400 to 511927. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_124_5 : joinScan keyJoint noMark 510400 (((pieceAt 124).plan.drop 641).take 128) = some 464 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_6 : joinScan keyJoint noMark 510906 (((pieceAt 124).plan.drop 769).take 128) = some 472 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_7 : joinScan keyJoint noMark 511421 (((pieceAt 124).plan.drop 897).take 128) = some 465 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_124_first : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 128) = some 472 :=
  key_124_0

theorem key_124_to_1 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 257) = some 945 :=
  (cut_take 507833 (pieceAt 124).plan 128 129).sum (by decide +kernel)
    (by decide +kernel) key_124_first key_124_1 rfl

theorem key_124_to_2 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 385) = some 1409 :=
  (cut_take 507833 (pieceAt 124).plan 257 128).sum (by decide +kernel)
    (by decide +kernel) key_124_to_1 key_124_2 rfl

theorem key_124_to_3 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 512) = some 1880 :=
  (cut_take 507833 (pieceAt 124).plan 385 127).sum (by decide +kernel)
    (by decide +kernel) key_124_to_2 key_124_3 rfl

theorem key_124_to_4 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 641) = some 2353 :=
  (cut_take 507833 (pieceAt 124).plan 512 129).sum (by decide +kernel)
    (by decide +kernel) key_124_to_3 key_124_4 rfl

theorem key_124_to_5 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 769) = some 2817 :=
  (cut_take 507833 (pieceAt 124).plan 641 128).sum (by decide +kernel)
    (by decide +kernel) key_124_to_4 key_124_5 rfl

theorem key_124_to_6 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 897) = some 3289 :=
  (cut_take 507833 (pieceAt 124).plan 769 128).sum (by decide +kernel)
    (by decide +kernel) key_124_to_5 key_124_6 rfl

theorem key_124_to_7 : joinScan keyJoint noMark 507833 ((pieceAt 124).plan.take 1025) = some 3754 :=
  (cut_take 507833 (pieceAt 124).plan 897 128).sum (by decide +kernel)
    (by decide +kernel) key_124_to_6 key_124_7 rfl

/-- **Key piece 124,** the entry of the list `J7.pieces`. -/
theorem key_124 : PieceOK (pieceAt 124) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_124_to_7

end PriceKey
