import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part217
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part218

/-! Key piece 71 of 128, ranks 293523 to 294890. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_071_4 : joinScan keyJoint noMark 293523 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_071_5 : joinScan keyJoint noMark 294211 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_071_to_1 : joinScan keyJoint noMark 290795 [⟨0,171⟩] = some 1043 :=
  (cut_octs 290795 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_071_0 key_071_1 rfl

theorem key_071_to_2 : joinScan keyJoint noMark 290795 [⟨0,256⟩] = some 1568 :=
  (cut_octs 290795 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_071_to_1 key_071_2 rfl

theorem key_071_to_3 : joinScan keyJoint noMark 290795 [⟨0,341⟩] = some 2086 :=
  (cut_octs 290795 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_071_to_2 key_071_3 rfl

theorem key_071_to_4 : joinScan keyJoint noMark 290795 [⟨0,427⟩] = some 2611 :=
  (cut_octs 290795 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_071_to_3 key_071_4 rfl

theorem key_071_to_5 : joinScan keyJoint noMark 290795 [⟨0,512⟩] = some 3136 :=
  (cut_octs 290795 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_071_to_4 key_071_5 rfl

/-- **Key piece 71,** the entry of the list `J7.pieces`. -/
theorem key_071 : PieceOK (pieceAt 71) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_071_to_5

end PriceKey
