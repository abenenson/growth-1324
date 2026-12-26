import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part119
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part120
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part121

/-! Key piece 39 of 128, ranks 163038 to 163820. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_039_9 : joinScan keyJoint noMark 163038 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_10 : joinScan keyJoint noMark 163299 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_11 : joinScan keyJoint noMark 163560 [⟨261,0⟩] = some 261 := by
  rw [key_quick]
  decide +kernel

theorem key_039_to_1 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨280,0⟩] = some 1337 :=
  (cut_ones 159725 [⟨0,151⟩] 19 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_0 key_039_1 rfl

theorem key_039_to_2 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨540,0⟩] = some 1597 :=
  (cut_ones 159725 [⟨0,151⟩] 280 260 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_1 key_039_2 rfl

theorem key_039_to_3 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨801,0⟩] = some 1858 :=
  (cut_ones 159725 [⟨0,151⟩] 540 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_2 key_039_3 rfl

theorem key_039_to_4 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨1062,0⟩] = some 2119 :=
  (cut_ones 159725 [⟨0,151⟩] 801 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_3 key_039_4 rfl

theorem key_039_to_5 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨1323,0⟩] = some 2380 :=
  (cut_ones 159725 [⟨0,151⟩] 1062 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_4 key_039_5 rfl

theorem key_039_to_6 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨1584,0⟩] = some 2641 :=
  (cut_ones 159725 [⟨0,151⟩] 1323 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_5 key_039_6 rfl

theorem key_039_to_7 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨1845,0⟩] = some 2902 :=
  (cut_ones 159725 [⟨0,151⟩] 1584 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_6 key_039_7 rfl

theorem key_039_to_8 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨2105,0⟩] = some 3162 :=
  (cut_ones 159725 [⟨0,151⟩] 1845 260 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_7 key_039_8 rfl

theorem key_039_to_9 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨2366,0⟩] = some 3423 :=
  (cut_ones 159725 [⟨0,151⟩] 2105 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_8 key_039_9 rfl

theorem key_039_to_10 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨2627,0⟩] = some 3684 :=
  (cut_ones 159725 [⟨0,151⟩] 2366 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_9 key_039_10 rfl

theorem key_039_to_11 : joinScan keyJoint noMark 159725 [⟨0,151⟩,⟨2888,0⟩] = some 3945 :=
  (cut_ones 159725 [⟨0,151⟩] 2627 261 0 []).sum (by decide +kernel) (by decide +kernel)
    key_039_to_10 key_039_11 rfl

/-- **Key piece 39,** the entry of the list `J7.pieces`. -/
theorem key_039 : PieceOK (pieceAt 39) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_039_to_11

end PriceKey
