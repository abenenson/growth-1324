import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part113
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part114

/-! Key piece 37 of 128, ranks 154261 to 155628. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_037_4 : joinScan keyJoint noMark 154261 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_037_5 : joinScan keyJoint noMark 154949 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_037_to_1 : joinScan keyJoint noMark 151533 [⟨0,171⟩] = some 1099 :=
  (cut_octs 151533 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_037_0 key_037_1 rfl

theorem key_037_to_2 : joinScan keyJoint noMark 151533 [⟨0,256⟩] = some 1694 :=
  (cut_octs 151533 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_037_to_1 key_037_2 rfl

theorem key_037_to_3 : joinScan keyJoint noMark 151533 [⟨0,341⟩] = some 1995 :=
  (cut_octs 151533 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_037_to_2 key_037_3 rfl

theorem key_037_to_4 : joinScan keyJoint noMark 151533 [⟨0,427⟩] = some 2597 :=
  (cut_octs 151533 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_037_to_3 key_037_4 rfl

theorem key_037_to_5 : joinScan keyJoint noMark 151533 [⟨0,512⟩] = some 3192 :=
  (cut_octs 151533 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_037_to_4 key_037_5 rfl

/-- **Key piece 37,** the entry of the list `J7.pieces`. -/
theorem key_037 : PieceOK (pieceAt 37) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_037_to_5

end PriceKey
