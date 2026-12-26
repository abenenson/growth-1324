import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part157
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part158

/-! Key piece 51 of 128, ranks 211603 to 212970. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_051_4 : joinScan keyJoint noMark 211603 [⟨0,86⟩] = some 434 := by
  rw [key_quick]
  decide +kernel

theorem key_051_5 : joinScan keyJoint noMark 212291 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_051_to_1 : joinScan keyJoint noMark 208875 [⟨0,171⟩] = some 952 :=
  (cut_octs 208875 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_051_0 key_051_1 rfl

theorem key_051_to_2 : joinScan keyJoint noMark 208875 [⟨0,256⟩] = some 1204 :=
  (cut_octs 208875 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_051_to_1 key_051_2 rfl

theorem key_051_to_3 : joinScan keyJoint noMark 208875 [⟨0,341⟩] = some 1204 :=
  (cut_octs 208875 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_051_to_2 key_051_3 rfl

theorem key_051_to_4 : joinScan keyJoint noMark 208875 [⟨0,427⟩] = some 1638 :=
  (cut_octs 208875 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_051_to_3 key_051_4 rfl

theorem key_051_to_5 : joinScan keyJoint noMark 208875 [⟨0,512⟩] = some 2058 :=
  (cut_octs 208875 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_051_to_4 key_051_5 rfl

/-- **Key piece 51,** the entry of the list `J7.pieces`. -/
theorem key_051 : PieceOK (pieceAt 51) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_051_to_5

end PriceKey
