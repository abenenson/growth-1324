import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part292
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part293

/-! Key piece 96 of 128, ranks 395915 to 397282. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_096_4 : joinScan keyJoint noMark 395915 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_096_5 : joinScan keyJoint noMark 396603 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_096_to_1 : joinScan keyJoint noMark 393187 [⟨0,171⟩] = some 945 :=
  (cut_octs 393187 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_096_0 key_096_1 rfl

theorem key_096_to_2 : joinScan keyJoint noMark 393187 [⟨0,256⟩] = some 1372 :=
  (cut_octs 393187 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_096_to_1 key_096_2 rfl

theorem key_096_to_3 : joinScan keyJoint noMark 393187 [⟨0,341⟩] = some 1841 :=
  (cut_octs 393187 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_096_to_2 key_096_3 rfl

theorem key_096_to_4 : joinScan keyJoint noMark 393187 [⟨0,427⟩] = some 2317 :=
  (cut_octs 393187 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_096_to_3 key_096_4 rfl

theorem key_096_to_5 : joinScan keyJoint noMark 393187 [⟨0,512⟩] = some 2744 :=
  (cut_octs 393187 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_096_to_4 key_096_5 rfl

/-- **Key piece 96,** the entry of the list `J7.pieces`. -/
theorem key_096 : PieceOK (pieceAt 96) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_096_to_5

end PriceKey
