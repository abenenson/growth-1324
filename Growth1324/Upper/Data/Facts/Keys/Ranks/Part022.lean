import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part019
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part020
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part021

/-! Key piece 6 of 128, ranks 26679 to 28660. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_006_8 : joinScan keyJoint noMark 26679 [⟨264,0⟩] = some 264 := by
  rw [key_quick]
  decide +kernel

theorem key_006_9 : joinScan keyJoint noMark 26943 [⟨230,21⟩] = some 377 := by
  rw [key_quick]
  decide +kernel

theorem key_006_10 : joinScan keyJoint noMark 27341 [⟨0,165⟩] = some 1155 := by
  rw [key_quick]
  decide +kernel

theorem key_006_to_1 : joinScan keyJoint noMark 24567 [⟨528,0⟩] = some 528 :=
  (cut_ones 24567 [] 264 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_0 key_006_1 rfl

theorem key_006_to_2 : joinScan keyJoint noMark 24567 [⟨792,0⟩] = some 792 :=
  (cut_ones 24567 [] 528 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_1 key_006_2 rfl

theorem key_006_to_3 : joinScan keyJoint noMark 24567 [⟨1056,0⟩] = some 1056 :=
  (cut_ones 24567 [] 792 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_2 key_006_3 rfl

theorem key_006_to_4 : joinScan keyJoint noMark 24567 [⟨1320,0⟩] = some 1320 :=
  (cut_ones 24567 [] 1056 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_3 key_006_4 rfl

theorem key_006_to_5 : joinScan keyJoint noMark 24567 [⟨1584,0⟩] = some 1584 :=
  (cut_ones 24567 [] 1320 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_4 key_006_5 rfl

theorem key_006_to_6 : joinScan keyJoint noMark 24567 [⟨1848,0⟩] = some 1848 :=
  (cut_ones 24567 [] 1584 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_5 key_006_6 rfl

theorem key_006_to_7 : joinScan keyJoint noMark 24567 [⟨2112,0⟩] = some 2112 :=
  (cut_ones 24567 [] 1848 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_6 key_006_7 rfl

theorem key_006_to_8 : joinScan keyJoint noMark 24567 [⟨2376,0⟩] = some 2376 :=
  (cut_ones 24567 [] 2112 264 0 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_7 key_006_8 rfl

theorem key_006_to_9 : joinScan keyJoint noMark 24567 [⟨2606,21⟩] = some 2753 :=
  (cut_ones 24567 [] 2376 230 21 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_8 key_006_9 rfl

theorem key_006_to_10 : joinScan keyJoint noMark 24567 [⟨2606,186⟩] = some 3908 :=
  (cut_octs 24567 [] 2606 21 165 []).sum (by decide +kernel) (by decide +kernel)
    key_006_to_9 key_006_10 rfl

/-- **Key piece 6,** the entry of the list `J7.pieces`. -/
theorem key_006 : PieceOK (pieceAt 6) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_006_to_10

end PriceKey
