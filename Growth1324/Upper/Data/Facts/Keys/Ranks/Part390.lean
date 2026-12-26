import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part388
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part389

/-! Key piece 127 of 128, ranks 520172 to 520197. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_127_4 : joinScan keyJoint noMark 520172 (((pieceAt 127).plan.drop 52).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_127_5 : joinScan keyJoint noMark 520185 (((pieceAt 127).plan.drop 65).take 13) = some 13 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_127_first : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 13) = some 13 :=
  key_127_0

theorem key_127_to_1 : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 26) = some 26 :=
  (cut_take 520120 (pieceAt 127).plan 13 13).sum (by decide +kernel)
    (by decide +kernel) key_127_first key_127_1 rfl

theorem key_127_to_2 : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 39) = some 39 :=
  (cut_take 520120 (pieceAt 127).plan 26 13).sum (by decide +kernel)
    (by decide +kernel) key_127_to_1 key_127_2 rfl

theorem key_127_to_3 : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 52) = some 52 :=
  (cut_take 520120 (pieceAt 127).plan 39 13).sum (by decide +kernel)
    (by decide +kernel) key_127_to_2 key_127_3 rfl

theorem key_127_to_4 : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 65) = some 65 :=
  (cut_take 520120 (pieceAt 127).plan 52 13).sum (by decide +kernel)
    (by decide +kernel) key_127_to_3 key_127_4 rfl

theorem key_127_to_5 : joinScan keyJoint noMark 520120 ((pieceAt 127).plan.take 78) = some 78 :=
  (cut_take 520120 (pieceAt 127).plan 65 13).sum (by decide +kernel)
    (by decide +kernel) key_127_to_4 key_127_5 rfl

/-- **Key piece 127,** the entry of the list `J7.pieces`. -/
theorem key_127 : PieceOK (pieceAt 127) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_127_to_5

end PriceKey
