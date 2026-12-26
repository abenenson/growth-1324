import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part226
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part227

/-! Key piece 74 of 128, ranks 305811 to 307178. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_074_4 : joinScan keyJoint noMark 305811 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_074_5 : joinScan keyJoint noMark 306499 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_074_to_1 : joinScan keyJoint noMark 303083 [⟨0,171⟩] = some 777 :=
  (cut_octs 303083 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_074_0 key_074_1 rfl

theorem key_074_to_2 : joinScan keyJoint noMark 303083 [⟨0,256⟩] = some 1302 :=
  (cut_octs 303083 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_074_to_1 key_074_2 rfl

theorem key_074_to_3 : joinScan keyJoint noMark 303083 [⟨0,341⟩] = some 1827 :=
  (cut_octs 303083 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_074_to_2 key_074_3 rfl

theorem key_074_to_4 : joinScan keyJoint noMark 303083 [⟨0,427⟩] = some 2114 :=
  (cut_octs 303083 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_074_to_3 key_074_4 rfl

theorem key_074_to_5 : joinScan keyJoint noMark 303083 [⟨0,512⟩] = some 2639 :=
  (cut_octs 303083 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_074_to_4 key_074_5 rfl

/-- **Key piece 74,** the entry of the list `J7.pieces`. -/
theorem key_074 : PieceOK (pieceAt 74) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_074_to_5

end PriceKey
