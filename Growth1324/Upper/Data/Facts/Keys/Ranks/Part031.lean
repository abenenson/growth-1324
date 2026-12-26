import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part029
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part030

/-! Key piece 9 of 128, ranks 39581 to 40948. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_009_4 : joinScan keyJoint noMark 39581 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_009_5 : joinScan keyJoint noMark 40269 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_009_to_1 : joinScan keyJoint noMark 36853 [⟨0,171⟩] = some 903 :=
  (cut_octs 36853 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_009_0 key_009_1 rfl

theorem key_009_to_2 : joinScan keyJoint noMark 36853 [⟨0,256⟩] = some 1372 :=
  (cut_octs 36853 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_009_to_1 key_009_2 rfl

theorem key_009_to_3 : joinScan keyJoint noMark 36853 [⟨0,341⟩] = some 1792 :=
  (cut_octs 36853 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_009_to_2 key_009_3 rfl

theorem key_009_to_4 : joinScan keyJoint noMark 36853 [⟨0,427⟩] = some 2275 :=
  (cut_octs 36853 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_009_to_3 key_009_4 rfl

theorem key_009_to_5 : joinScan keyJoint noMark 36853 [⟨0,512⟩] = some 2744 :=
  (cut_octs 36853 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_009_to_4 key_009_5 rfl

/-- **Key piece 9,** the entry of the list `J7.pieces`. -/
theorem key_009 : PieceOK (pieceAt 9) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_009_to_5

end PriceKey
