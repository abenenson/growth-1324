import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part368
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part369

/-! Key piece 121 of 128, ranks 498299 to 499640. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_121_4 : joinScan keyJoint noMark 498299 (((pieceAt 121).plan.drop 74).take 17) = some 641 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_121_5 : joinScan keyJoint noMark 499051 (((pieceAt 121).plan.drop 91).take 19) = some 505 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_121_first : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 21) = some 708 :=
  key_121_0

theorem key_121_to_1 : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 36) = some 1197 :=
  (cut_take 495549 (pieceAt 121).plan 21 15).sum (by decide +kernel)
    (by decide +kernel) key_121_first key_121_1 rfl

theorem key_121_to_2 : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 56) = some 1849 :=
  (cut_take 495549 (pieceAt 121).plan 36 20).sum (by decide +kernel)
    (by decide +kernel) key_121_to_1 key_121_2 rfl

theorem key_121_to_3 : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 74) = some 2349 :=
  (cut_take 495549 (pieceAt 121).plan 56 18).sum (by decide +kernel)
    (by decide +kernel) key_121_to_2 key_121_3 rfl

theorem key_121_to_4 : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 91) = some 2990 :=
  (cut_take 495549 (pieceAt 121).plan 74 17).sum (by decide +kernel)
    (by decide +kernel) key_121_to_3 key_121_4 rfl

theorem key_121_to_5 : joinScan keyJoint noMark 495549 ((pieceAt 121).plan.take 110) = some 3495 :=
  (cut_take 495549 (pieceAt 121).plan 91 19).sum (by decide +kernel)
    (by decide +kernel) key_121_to_4 key_121_5 rfl

/-- **Key piece 121,** the entry of the list `J7.pieces`. -/
theorem key_121 : PieceOK (pieceAt 121) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_121_to_5

end PriceKey
