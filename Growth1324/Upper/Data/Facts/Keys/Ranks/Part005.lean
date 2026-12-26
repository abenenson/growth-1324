import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part003
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part004

/-! Key piece 1 of 128, ranks 6180 to 8182. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_001_5 : joinScan keyJoint noMark 6180 [⟨246,0⟩] = some 246 := by
  rw [key_quick]
  decide +kernel

theorem key_001_6 : joinScan keyJoint noMark 6426 [⟨173,45⟩] = some 488 := by
  rw [key_quick]
  decide +kernel

theorem key_001_7 : joinScan keyJoint noMark 6959 [⟨0,153⟩] = some 1008 := by
  rw [key_quick]
  decide +kernel

theorem key_001_to_1 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨275,0⟩] = some 1185 :=
  (cut_ones 4089 [⟨0,135⟩] 29 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_001_0 key_001_1 rfl

theorem key_001_to_2 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨520,0⟩] = some 1430 :=
  (cut_ones 4089 [⟨0,135⟩] 275 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_1 key_001_2 rfl

theorem key_001_to_3 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨766,0⟩] = some 1676 :=
  (cut_ones 4089 [⟨0,135⟩] 520 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_2 key_001_3 rfl

theorem key_001_to_4 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨1011,0⟩] = some 1921 :=
  (cut_ones 4089 [⟨0,135⟩] 766 245 0 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_3 key_001_4 rfl

theorem key_001_to_5 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨1257,0⟩] = some 2167 :=
  (cut_ones 4089 [⟨0,135⟩] 1011 246 0 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_4 key_001_5 rfl

theorem key_001_to_6 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨1430,45⟩] = some 2655 :=
  (cut_ones 4089 [⟨0,135⟩] 1257 173 45 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_5 key_001_6 rfl

theorem key_001_to_7 : joinScan keyJoint noMark 4089 [⟨0,135⟩,⟨1430,198⟩] = some 3663 :=
  (cut_octs 4089 [⟨0,135⟩] 1430 45 153 []).sum (by decide +kernel) (by decide +kernel)
    key_001_to_6 key_001_7 rfl

/-- **Key piece 1,** the entry of the list `J7.pieces`. -/
theorem key_001 : PieceOK (pieceAt 1) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_001_to_7

end PriceKey
