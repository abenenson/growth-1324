import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part116
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part117

/-! Key piece 38 of 128, ranks 158357 to 159724. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_038_4 : joinScan keyJoint noMark 158357 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_038_5 : joinScan keyJoint noMark 159045 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_038_to_1 : joinScan keyJoint noMark 155629 [⟨0,171⟩] = some 1197 :=
  (cut_octs 155629 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_038_0 key_038_1 rfl

theorem key_038_to_2 : joinScan keyJoint noMark 155629 [⟨0,256⟩] = some 1792 :=
  (cut_octs 155629 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_038_to_1 key_038_2 rfl

theorem key_038_to_3 : joinScan keyJoint noMark 155629 [⟨0,341⟩] = some 2387 :=
  (cut_octs 155629 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_038_to_2 key_038_3 rfl

theorem key_038_to_4 : joinScan keyJoint noMark 155629 [⟨0,427⟩] = some 2989 :=
  (cut_octs 155629 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_038_to_3 key_038_4 rfl

theorem key_038_to_5 : joinScan keyJoint noMark 155629 [⟨0,512⟩] = some 3584 :=
  (cut_octs 155629 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_038_to_4 key_038_5 rfl

/-- **Key piece 38,** the entry of the list `J7.pieces`. -/
theorem key_038 : PieceOK (pieceAt 38) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_038_to_5

end PriceKey
