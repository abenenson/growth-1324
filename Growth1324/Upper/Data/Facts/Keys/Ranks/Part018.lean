import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part015
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part016
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part017

/-! Key piece 5 of 128, ranks 23780 to 24566. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_005_7 : joinScan keyJoint noMark 23780 [⟨262,0⟩] = some 262 := by
  rw [key_quick]
  decide +kernel

theorem key_005_8 : joinScan keyJoint noMark 24042 [⟨263,0⟩] = some 263 := by
  rw [key_quick]
  decide +kernel

theorem key_005_9 : joinScan keyJoint noMark 24305 [⟨262,0⟩] = some 262 := by
  rw [key_quick]
  decide +kernel

theorem key_005_to_1 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨156,0⟩] = some 1766 :=
  (cut_octs 20471 [] 0 164 66 [⟨156,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_005_0 key_005_1 rfl

theorem key_005_to_2 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨419,0⟩] = some 2029 :=
  (cut_ones 20471 [⟨0,230⟩] 156 263 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_1 key_005_2 rfl

theorem key_005_to_3 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨681,0⟩] = some 2291 :=
  (cut_ones 20471 [⟨0,230⟩] 419 262 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_2 key_005_3 rfl

theorem key_005_to_4 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨944,0⟩] = some 2554 :=
  (cut_ones 20471 [⟨0,230⟩] 681 263 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_3 key_005_4 rfl

theorem key_005_to_5 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨1206,0⟩] = some 2816 :=
  (cut_ones 20471 [⟨0,230⟩] 944 262 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_4 key_005_5 rfl

theorem key_005_to_6 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨1469,0⟩] = some 3079 :=
  (cut_ones 20471 [⟨0,230⟩] 1206 263 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_5 key_005_6 rfl

theorem key_005_to_7 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨1731,0⟩] = some 3341 :=
  (cut_ones 20471 [⟨0,230⟩] 1469 262 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_6 key_005_7 rfl

theorem key_005_to_8 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨1994,0⟩] = some 3604 :=
  (cut_ones 20471 [⟨0,230⟩] 1731 263 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_7 key_005_8 rfl

theorem key_005_to_9 : joinScan keyJoint noMark 20471 [⟨0,230⟩,⟨2256,0⟩] = some 3866 :=
  (cut_ones 20471 [⟨0,230⟩] 1994 262 0 []).sum (by decide +kernel) (by decide +kernel)
    key_005_to_8 key_005_9 rfl

/-- **Key piece 5,** the entry of the list `J7.pieces`. -/
theorem key_005 : PieceOK (pieceAt 5) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_005_to_9

end PriceKey
