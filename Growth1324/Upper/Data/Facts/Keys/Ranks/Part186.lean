import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part184
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part185

/-! Key piece 60 of 128, ranks 248467 to 249834. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_060_4 : joinScan keyJoint noMark 248467 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_060_5 : joinScan keyJoint noMark 249155 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_060_to_1 : joinScan keyJoint noMark 245739 [⟨0,171⟩] = some 1050 :=
  (cut_octs 245739 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_060_0 key_060_1 rfl

theorem key_060_to_2 : joinScan keyJoint noMark 245739 [⟨0,256⟩] = some 1568 :=
  (cut_octs 245739 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_060_to_1 key_060_2 rfl

theorem key_060_to_3 : joinScan keyJoint noMark 245739 [⟨0,341⟩] = some 2086 :=
  (cut_octs 245739 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_060_to_2 key_060_3 rfl

theorem key_060_to_4 : joinScan keyJoint noMark 245739 [⟨0,427⟩] = some 2618 :=
  (cut_octs 245739 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_060_to_3 key_060_4 rfl

theorem key_060_to_5 : joinScan keyJoint noMark 245739 [⟨0,512⟩] = some 3136 :=
  (cut_octs 245739 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_060_to_4 key_060_5 rfl

/-- **Key piece 60,** the entry of the list `J7.pieces`. -/
theorem key_060 : PieceOK (pieceAt 60) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_060_to_5

end PriceKey
