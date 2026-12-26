import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part365
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part366

/-! Key piece 120 of 128, ranks 494288 to 495548. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_120_4 : joinScan keyJoint noMark 494288 (((pieceAt 120).plan.drop 32).take 17) = some 641 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_120_5 : joinScan keyJoint noMark 495040 (((pieceAt 120).plan.drop 49).take 15) = some 433 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_120_first : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 7) = some 737 :=
  key_120_0

theorem key_120_to_1 : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 13) = some 1383 :=
  (cut_take 491459 (pieceAt 120).plan 7 6).sum (by decide +kernel)
    (by decide +kernel) key_120_first key_120_1 rfl

theorem key_120_to_2 : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 19) = some 2029 :=
  (cut_take 491459 (pieceAt 120).plan 13 6).sum (by decide +kernel)
    (by decide +kernel) key_120_to_1 key_120_2 rfl

theorem key_120_to_3 : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 32) = some 2366 :=
  (cut_take 491459 (pieceAt 120).plan 19 13).sum (by decide +kernel)
    (by decide +kernel) key_120_to_2 key_120_3 rfl

theorem key_120_to_4 : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 49) = some 3007 :=
  (cut_take 491459 (pieceAt 120).plan 32 17).sum (by decide +kernel)
    (by decide +kernel) key_120_to_3 key_120_4 rfl

theorem key_120_to_5 : joinScan keyJoint noMark 491459 ((pieceAt 120).plan.take 64) = some 3440 :=
  (cut_take 491459 (pieceAt 120).plan 49 15).sum (by decide +kernel)
    (by decide +kernel) key_120_to_4 key_120_5 rfl

/-- **Key piece 120,** the entry of the list `J7.pieces`. -/
theorem key_120 : PieceOK (pieceAt 120) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_120_to_5

end PriceKey
