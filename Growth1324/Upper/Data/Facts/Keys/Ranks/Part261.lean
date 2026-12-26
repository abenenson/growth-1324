import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part259
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part260

/-! Key piece 85 of 128, ranks 350867 to 352234. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_085_4 : joinScan keyJoint noMark 350867 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_085_5 : joinScan keyJoint noMark 351555 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_085_to_1 : joinScan keyJoint noMark 348139 [⟨0,171⟩] = some 1197 :=
  (cut_octs 348139 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_085_0 key_085_1 rfl

theorem key_085_to_2 : joinScan keyJoint noMark 348139 [⟨0,256⟩] = some 1372 :=
  (cut_octs 348139 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_085_to_1 key_085_2 rfl

theorem key_085_to_3 : joinScan keyJoint noMark 348139 [⟨0,341⟩] = some 1463 :=
  (cut_octs 348139 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_085_to_2 key_085_3 rfl

theorem key_085_to_4 : joinScan keyJoint noMark 348139 [⟨0,427⟩] = some 2065 :=
  (cut_octs 348139 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_085_to_3 key_085_4 rfl

theorem key_085_to_5 : joinScan keyJoint noMark 348139 [⟨0,512⟩] = some 2660 :=
  (cut_octs 348139 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_085_to_4 key_085_5 rfl

/-- **Key piece 85,** the entry of the list `J7.pieces`. -/
theorem key_085 : PieceOK (pieceAt 85) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_085_to_5

end PriceKey
