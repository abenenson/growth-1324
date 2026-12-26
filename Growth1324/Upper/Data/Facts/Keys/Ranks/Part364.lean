import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part362
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part363

/-! Key piece 119 of 128, ranks 490200 to 491458. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_119_4 : joinScan keyJoint noMark 490200 (((pieceAt 119).plan.drop 24).take 5) = some 520 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_119_5 : joinScan keyJoint noMark 490827 (((pieceAt 119).plan.drop 29).take 2) = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_119_first : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 7) = some 905 :=
  key_119_0

theorem key_119_to_1 : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 13) = some 1551 :=
  (cut_take 487366 (pieceAt 119).plan 7 6).sum (by decide +kernel)
    (by decide +kernel) key_119_first key_119_1 rfl

theorem key_119_to_2 : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 19) = some 2197 :=
  (cut_take 487366 (pieceAt 119).plan 13 6).sum (by decide +kernel)
    (by decide +kernel) key_119_to_1 key_119_2 rfl

theorem key_119_to_3 : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 24) = some 2360 :=
  (cut_take 487366 (pieceAt 119).plan 19 5).sum (by decide +kernel)
    (by decide +kernel) key_119_to_2 key_119_3 rfl

theorem key_119_to_4 : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 29) = some 2880 :=
  (cut_take 487366 (pieceAt 119).plan 24 5).sum (by decide +kernel)
    (by decide +kernel) key_119_to_3 key_119_4 rfl

theorem key_119_to_5 : joinScan keyJoint noMark 487366 ((pieceAt 119).plan.take 31) = some 3398 :=
  (cut_take 487366 (pieceAt 119).plan 29 2).sum (by decide +kernel)
    (by decide +kernel) key_119_to_4 key_119_5 rfl

/-- **Key piece 119,** the entry of the list `J7.pieces`. -/
theorem key_119 : PieceOK (pieceAt 119) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_119_to_5

end PriceKey
