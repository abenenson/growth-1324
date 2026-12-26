import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part023
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part024

/-! Key piece 7 of 128, ranks 31389 to 32756. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_007_4 : joinScan keyJoint noMark 31389 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_007_5 : joinScan keyJoint noMark 32077 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_007_to_1 : joinScan keyJoint noMark 28661 [⟨0,171⟩] = some 1197 :=
  (cut_octs 28661 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_007_0 key_007_1 rfl

theorem key_007_to_2 : joinScan keyJoint noMark 28661 [⟨0,256⟩] = some 1778 :=
  (cut_octs 28661 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_007_to_1 key_007_2 rfl

theorem key_007_to_3 : joinScan keyJoint noMark 28661 [⟨0,341⟩] = some 2296 :=
  (cut_octs 28661 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_007_to_2 key_007_3 rfl

theorem key_007_to_4 : joinScan keyJoint noMark 28661 [⟨0,427⟩] = some 2828 :=
  (cut_octs 28661 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_007_to_3 key_007_4 rfl

theorem key_007_to_5 : joinScan keyJoint noMark 28661 [⟨0,512⟩] = some 3346 :=
  (cut_octs 28661 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_007_to_4 key_007_5 rfl

/-- **Key piece 7,** the entry of the list `J7.pieces`. -/
theorem key_007 : PieceOK (pieceAt 7) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_007_to_5

end PriceKey
