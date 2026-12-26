import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part178
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part179

/-! Key piece 58 of 128, ranks 240275 to 241642. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_058_4 : joinScan keyJoint noMark 240275 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_058_5 : joinScan keyJoint noMark 240963 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_058_to_1 : joinScan keyJoint noMark 237547 [⟨0,171⟩] = some 777 :=
  (cut_octs 237547 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_058_0 key_058_1 rfl

theorem key_058_to_2 : joinScan keyJoint noMark 237547 [⟨0,256⟩] = some 1295 :=
  (cut_octs 237547 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_058_to_1 key_058_2 rfl

theorem key_058_to_3 : joinScan keyJoint noMark 237547 [⟨0,341⟩] = some 1813 :=
  (cut_octs 237547 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_058_to_2 key_058_3 rfl

theorem key_058_to_4 : joinScan keyJoint noMark 237547 [⟨0,427⟩] = some 2345 :=
  (cut_octs 237547 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_058_to_3 key_058_4 rfl

theorem key_058_to_5 : joinScan keyJoint noMark 237547 [⟨0,512⟩] = some 2863 :=
  (cut_octs 237547 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_058_to_4 key_058_5 rfl

/-- **Key piece 58,** the entry of the list `J7.pieces`. -/
theorem key_058 : PieceOK (pieceAt 58) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_058_to_5

end PriceKey
