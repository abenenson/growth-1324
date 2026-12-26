import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part098
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part099

/-! Key piece 32 of 128, ranks 133781 to 135148. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_032_4 : joinScan keyJoint noMark 133781 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_032_5 : joinScan keyJoint noMark 134469 [⟨0,85⟩] = some 581 := by
  rw [key_quick]
  decide +kernel

theorem key_032_to_1 : joinScan keyJoint noMark 131053 [⟨0,171⟩] = some 1043 :=
  (cut_octs 131053 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_032_0 key_032_1 rfl

theorem key_032_to_2 : joinScan keyJoint noMark 131053 [⟨0,256⟩] = some 1568 :=
  (cut_octs 131053 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_032_to_1 key_032_2 rfl

theorem key_032_to_3 : joinScan keyJoint noMark 131053 [⟨0,341⟩] = some 2086 :=
  (cut_octs 131053 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_032_to_2 key_032_3 rfl

theorem key_032_to_4 : joinScan keyJoint noMark 131053 [⟨0,427⟩] = some 2618 :=
  (cut_octs 131053 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_032_to_3 key_032_4 rfl

theorem key_032_to_5 : joinScan keyJoint noMark 131053 [⟨0,512⟩] = some 3199 :=
  (cut_octs 131053 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_032_to_4 key_032_5 rfl

/-- **Key piece 32,** the entry of the list `J7.pieces`. -/
theorem key_032 : PieceOK (pieceAt 32) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_032_to_5

end PriceKey
