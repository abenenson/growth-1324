import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part384
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part385
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part386

/-! Key piece 126 of 128, ranks 519097 to 520119. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_126_12 : joinScan keyJoint noMark 519097 (((pieceAt 126).plan.drop 3073).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_13 : joinScan keyJoint noMark 519353 (((pieceAt 126).plan.drop 3329).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_14 : joinScan keyJoint noMark 519609 (((pieceAt 126).plan.drop 3585).take 256) = some 256 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_15 : joinScan keyJoint noMark 519865 (((pieceAt 126).plan.drop 3841).take 255) = some 255 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_126_first : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 257) = some 257 :=
  key_126_0

theorem key_126_to_1 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 512) = some 512 :=
  (cut_take 516024 (pieceAt 126).plan 257 255).sum (by decide +kernel)
    (by decide +kernel) key_126_first key_126_1 rfl

theorem key_126_to_2 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 768) = some 768 :=
  (cut_take 516024 (pieceAt 126).plan 512 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_1 key_126_2 rfl

theorem key_126_to_3 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 1024) = some 1024 :=
  (cut_take 516024 (pieceAt 126).plan 768 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_2 key_126_3 rfl

theorem key_126_to_4 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 1280) = some 1280 :=
  (cut_take 516024 (pieceAt 126).plan 1024 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_3 key_126_4 rfl

theorem key_126_to_5 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 1536) = some 1536 :=
  (cut_take 516024 (pieceAt 126).plan 1280 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_4 key_126_5 rfl

theorem key_126_to_6 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 1792) = some 1792 :=
  (cut_take 516024 (pieceAt 126).plan 1536 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_5 key_126_6 rfl

theorem key_126_to_7 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 2049) = some 2049 :=
  (cut_take 516024 (pieceAt 126).plan 1792 257).sum (by decide +kernel)
    (by decide +kernel) key_126_to_6 key_126_7 rfl

theorem key_126_to_8 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 2305) = some 2305 :=
  (cut_take 516024 (pieceAt 126).plan 2049 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_7 key_126_8 rfl

theorem key_126_to_9 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 2561) = some 2561 :=
  (cut_take 516024 (pieceAt 126).plan 2305 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_8 key_126_9 rfl

theorem key_126_to_10 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 2817) = some 2817 :=
  (cut_take 516024 (pieceAt 126).plan 2561 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_9 key_126_10 rfl

theorem key_126_to_11 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 3073) = some 3073 :=
  (cut_take 516024 (pieceAt 126).plan 2817 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_10 key_126_11 rfl

theorem key_126_to_12 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 3329) = some 3329 :=
  (cut_take 516024 (pieceAt 126).plan 3073 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_11 key_126_12 rfl

theorem key_126_to_13 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 3585) = some 3585 :=
  (cut_take 516024 (pieceAt 126).plan 3329 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_12 key_126_13 rfl

theorem key_126_to_14 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 3841) = some 3841 :=
  (cut_take 516024 (pieceAt 126).plan 3585 256).sum (by decide +kernel)
    (by decide +kernel) key_126_to_13 key_126_14 rfl

theorem key_126_to_15 : joinScan keyJoint noMark 516024 ((pieceAt 126).plan.take 4096) = some 4096 :=
  (cut_take 516024 (pieceAt 126).plan 3841 255).sum (by decide +kernel)
    (by decide +kernel) key_126_to_14 key_126_15 rfl

/-- **Key piece 126,** the entry of the list `J7.pieces`. -/
theorem key_126 : PieceOK (pieceAt 126) :=
  piece_take (by decide +kernel) (by decide +kernel) (by decide +kernel) key_126_to_15

end PriceKey
