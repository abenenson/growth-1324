import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part380
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part381
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part382

/-! Key piece 125 of 128, ranks 515011 to 516023. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_125_11 : joinScan keyJoint noMark 515011 (((pieceAt 125).plan.drop 2671).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_12 : joinScan keyJoint noMark 515264 (((pieceAt 125).plan.drop 2924).take 254) = some 254 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_13 : joinScan keyJoint noMark 515518 (((pieceAt 125).plan.drop 3178).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_14 : joinScan keyJoint noMark 515771 (((pieceAt 125).plan.drop 3431).take 253) = some 253 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_125_first : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 136) = some 502 :=
  key_125_0

theorem key_125_to_1 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 390) = some 756 :=
  (cut_take 511928 (pieceAt 125).plan 136 254).sum (by decide +kernel)
    (by decide +kernel) key_125_first key_125_1 rfl

theorem key_125_to_2 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 643) = some 1009 :=
  (cut_take 511928 (pieceAt 125).plan 390 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_1 key_125_2 rfl

theorem key_125_to_3 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 897) = some 1263 :=
  (cut_take 511928 (pieceAt 125).plan 643 254).sum (by decide +kernel)
    (by decide +kernel) key_125_to_2 key_125_3 rfl

theorem key_125_to_4 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 1150) = some 1516 :=
  (cut_take 511928 (pieceAt 125).plan 897 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_3 key_125_4 rfl

theorem key_125_to_5 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 1403) = some 1769 :=
  (cut_take 511928 (pieceAt 125).plan 1150 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_4 key_125_5 rfl

theorem key_125_to_6 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 1657) = some 2023 :=
  (cut_take 511928 (pieceAt 125).plan 1403 254).sum (by decide +kernel)
    (by decide +kernel) key_125_to_5 key_125_6 rfl

theorem key_125_to_7 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 1910) = some 2276 :=
  (cut_take 511928 (pieceAt 125).plan 1657 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_6 key_125_7 rfl

theorem key_125_to_8 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 2164) = some 2530 :=
  (cut_take 511928 (pieceAt 125).plan 1910 254).sum (by decide +kernel)
    (by decide +kernel) key_125_to_7 key_125_8 rfl

theorem key_125_to_9 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 2417) = some 2783 :=
  (cut_take 511928 (pieceAt 125).plan 2164 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_8 key_125_9 rfl

theorem key_125_to_10 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 2671) = some 3037 :=
  (cut_take 511928 (pieceAt 125).plan 2417 254).sum (by decide +kernel)
    (by decide +kernel) key_125_to_9 key_125_10 rfl

theorem key_125_to_11 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 2924) = some 3290 :=
  (cut_take 511928 (pieceAt 125).plan 2671 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_10 key_125_11 rfl

theorem key_125_to_12 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 3178) = some 3544 :=
  (cut_take 511928 (pieceAt 125).plan 2924 254).sum (by decide +kernel)
    (by decide +kernel) key_125_to_11 key_125_12 rfl

theorem key_125_to_13 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 3431) = some 3797 :=
  (cut_take 511928 (pieceAt 125).plan 3178 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_12 key_125_13 rfl

theorem key_125_to_14 : joinScan keyJoint noMark 511928 ((pieceAt 125).plan.take 3684) = some 4050 :=
  (cut_take 511928 (pieceAt 125).plan 3431 253).sum (by decide +kernel)
    (by decide +kernel) key_125_to_13 key_125_14 rfl

/-- **Key piece 125,** the entry of the list `J7.pieces`. -/
theorem key_125 : PieceOK (pieceAt 125) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_125_to_14

end PriceKey
