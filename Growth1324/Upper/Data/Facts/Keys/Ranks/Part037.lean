import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part035
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part036

/-! Key piece 11 of 128, ranks 47773 to 49140. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_011_4 : joinScan keyJoint noMark 47773 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_011_5 : joinScan keyJoint noMark 48461 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_011_to_1 : joinScan keyJoint noMark 45045 [⟨0,171⟩] = some 1001 :=
  (cut_octs 45045 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_011_0 key_011_1 rfl

theorem key_011_to_2 : joinScan keyJoint noMark 45045 [⟨0,256⟩] = some 1470 :=
  (cut_octs 45045 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_011_to_1 key_011_2 rfl

theorem key_011_to_3 : joinScan keyJoint noMark 45045 [⟨0,341⟩] = some 1890 :=
  (cut_octs 45045 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_011_to_2 key_011_3 rfl

theorem key_011_to_4 : joinScan keyJoint noMark 45045 [⟨0,427⟩] = some 2373 :=
  (cut_octs 45045 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_011_to_3 key_011_4 rfl

theorem key_011_to_5 : joinScan keyJoint noMark 45045 [⟨0,512⟩] = some 2842 :=
  (cut_octs 45045 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_011_to_4 key_011_5 rfl

/-- **Key piece 11,** the entry of the list `J7.pieces`. -/
theorem key_011 : PieceOK (pieceAt 11) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_011_to_5

end PriceKey
