import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part139
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part140

/-! Key piece 45 of 128, ranks 187027 to 188394. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_045_4 : joinScan keyJoint noMark 187027 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_045_5 : joinScan keyJoint noMark 187715 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_045_to_1 : joinScan keyJoint noMark 184299 [⟨0,171⟩] = some 952 :=
  (cut_octs 184299 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_045_0 key_045_1 rfl

theorem key_045_to_2 : joinScan keyJoint noMark 184299 [⟨0,256⟩] = some 1372 :=
  (cut_octs 184299 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_045_to_1 key_045_2 rfl

theorem key_045_to_3 : joinScan keyJoint noMark 184299 [⟨0,341⟩] = some 1841 :=
  (cut_octs 184299 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_045_to_2 key_045_3 rfl

theorem key_045_to_4 : joinScan keyJoint noMark 184299 [⟨0,427⟩] = some 2324 :=
  (cut_octs 184299 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_045_to_3 key_045_4 rfl

theorem key_045_to_5 : joinScan keyJoint noMark 184299 [⟨0,512⟩] = some 2744 :=
  (cut_octs 184299 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_045_to_4 key_045_5 rfl

/-- **Key piece 45,** the entry of the list `J7.pieces`. -/
theorem key_045 : PieceOK (pieceAt 45) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_045_to_5

end PriceKey
