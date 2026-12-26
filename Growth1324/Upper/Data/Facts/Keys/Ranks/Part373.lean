import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part371
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part372

/-! Key piece 122 of 128, ranks 502543 to 503736. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_122_4 : joinScan keyJoint noMark 502543 (((pieceAt 122).plan.drop 120).take 58) = some 545 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_122_5 : joinScan keyJoint noMark 503147 (((pieceAt 122).plan.drop 178).take 59) = some 533 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_122_first : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 21) = some 673 :=
  key_122_0

theorem key_122_to_1 : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 41) = some 1325 :=
  (cut_take 499641 (pieceAt 122).plan 21 20).sum (by decide +kernel)
    (by decide +kernel) key_122_first key_122_1 rfl

theorem key_122_to_2 : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 61) = some 1977 :=
  (cut_take 499641 (pieceAt 122).plan 41 20).sum (by decide +kernel)
    (by decide +kernel) key_122_to_1 key_122_2 rfl

theorem key_122_to_3 : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 120) = some 2506 :=
  (cut_take 499641 (pieceAt 122).plan 61 59).sum (by decide +kernel)
    (by decide +kernel) key_122_to_2 key_122_3 rfl

theorem key_122_to_4 : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 178) = some 3051 :=
  (cut_take 499641 (pieceAt 122).plan 120 58).sum (by decide +kernel)
    (by decide +kernel) key_122_to_3 key_122_4 rfl

theorem key_122_to_5 : joinScan keyJoint noMark 499641 ((pieceAt 122).plan.take 237) = some 3584 :=
  (cut_take 499641 (pieceAt 122).plan 178 59).sum (by decide +kernel)
    (by decide +kernel) key_122_to_4 key_122_5 rfl

/-- **Key piece 122,** the entry of the list `J7.pieces`. -/
theorem key_122 : PieceOK (pieceAt 122) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_122_to_5

end PriceKey
