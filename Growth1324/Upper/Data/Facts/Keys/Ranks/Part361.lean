import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part359
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part360

/-! Key piece 118 of 128, ranks 486124 to 487365. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_118_4 : joinScan keyJoint noMark 486124 (((pieceAt 118).plan.drop 19).take 6) = some 646 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_118_5 : joinScan keyJoint noMark 486901 (((pieceAt 118).plan.drop 25).take 6) = some 387 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_118_first : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 7) = some 1066 :=
  key_118_0

theorem key_118_to_1 : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 12) = some 1229 :=
  (cut_take 483273 (pieceAt 118).plan 7 5).sum (by decide +kernel)
    (by decide +kernel) key_118_first key_118_1 rfl

theorem key_118_to_2 : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 18) = some 1875 :=
  (cut_take 483273 (pieceAt 118).plan 12 6).sum (by decide +kernel)
    (by decide +kernel) key_118_to_1 key_118_2 rfl

theorem key_118_to_3 : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 19) = some 2358 :=
  (cut_take 483273 (pieceAt 118).plan 18 1).sum (by decide +kernel)
    (by decide +kernel) key_118_to_2 key_118_3 rfl

theorem key_118_to_4 : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 25) = some 3004 :=
  (cut_take 483273 (pieceAt 118).plan 19 6).sum (by decide +kernel)
    (by decide +kernel) key_118_to_3 key_118_4 rfl

theorem key_118_to_5 : joinScan keyJoint noMark 483273 ((pieceAt 118).plan.take 31) = some 3391 :=
  (cut_take 483273 (pieceAt 118).plan 25 6).sum (by decide +kernel)
    (by decide +kernel) key_118_to_4 key_118_5 rfl

/-- **Key piece 118,** the entry of the list `J7.pieces`. -/
theorem key_118 : PieceOK (pieceAt 118) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_118_to_5

end PriceKey
