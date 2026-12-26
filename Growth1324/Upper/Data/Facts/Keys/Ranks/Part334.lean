import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part332
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part333

/-! Key piece 109 of 128, ranks 449157 to 450524. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_109_4 : joinScan keyJoint noMark 449157 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_109_5 : joinScan keyJoint noMark 449845 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_109_to_1 : joinScan keyJoint noMark 446429 [⟨0,171⟩] = some 1071 :=
  (cut_octs 446429 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_109_0 key_109_1 rfl

theorem key_109_to_2 : joinScan keyJoint noMark 446429 [⟨0,256⟩] = some 1589 :=
  (cut_octs 446429 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_109_to_1 key_109_2 rfl

theorem key_109_to_3 : joinScan keyJoint noMark 446429 [⟨0,341⟩] = some 2058 :=
  (cut_octs 446429 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_109_to_2 key_109_3 rfl

theorem key_109_to_4 : joinScan keyJoint noMark 446429 [⟨0,427⟩] = some 2660 :=
  (cut_octs 446429 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_109_to_3 key_109_4 rfl

theorem key_109_to_5 : joinScan keyJoint noMark 446429 [⟨0,512⟩] = some 3255 :=
  (cut_octs 446429 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_109_to_4 key_109_5 rfl

/-- **Key piece 109,** the entry of the list `J7.pieces`. -/
theorem key_109 : PieceOK (pieceAt 109) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_109_to_5

end PriceKey
