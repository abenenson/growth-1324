import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part374
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part375

/-! Key piece 123 of 128, ranks 506551 to 507832. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_123_4 : joinScan keyJoint noMark 506551 (((pieceAt 123).plan.drop 275).take 69) = some 638 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_123_5 : joinScan keyJoint noMark 507258 (((pieceAt 123).plan.drop 344).take 132) = some 526 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_123_first : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 69) = some 650 :=
  key_123_0

theorem key_123_to_1 : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 137) = some 1279 :=
  (cut_take 503737 (pieceAt 123).plan 69 68).sum (by decide +kernel)
    (by decide +kernel) key_123_first key_123_1 rfl

theorem key_123_to_2 : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 206) = some 1909 :=
  (cut_take 503737 (pieceAt 123).plan 137 69).sum (by decide +kernel)
    (by decide +kernel) key_123_to_1 key_123_2 rfl

theorem key_123_to_3 : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 275) = some 2539 :=
  (cut_take 503737 (pieceAt 123).plan 206 69).sum (by decide +kernel)
    (by decide +kernel) key_123_to_2 key_123_3 rfl

theorem key_123_to_4 : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 344) = some 3177 :=
  (cut_take 503737 (pieceAt 123).plan 275 69).sum (by decide +kernel)
    (by decide +kernel) key_123_to_3 key_123_4 rfl

theorem key_123_to_5 : joinScan keyJoint noMark 503737 ((pieceAt 123).plan.take 476) = some 3703 :=
  (cut_take 503737 (pieceAt 123).plan 344 132).sum (by decide +kernel)
    (by decide +kernel) key_123_to_4 key_123_5 rfl

/-- **Key piece 123,** the entry of the list `J7.pieces`. -/
theorem key_123 : PieceOK (pieceAt 123) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_123_to_5

end PriceKey
