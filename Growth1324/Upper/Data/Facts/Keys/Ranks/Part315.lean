import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part313
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part314

/-! Key piece 103 of 128, ranks 424587 to 425954. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_103_4 : joinScan keyJoint noMark 424587 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_103_5 : joinScan keyJoint noMark 425275 [⟨0,85⟩] = some 560 := by
  rw [key_quick]
  decide +kernel

theorem key_103_to_1 : joinScan keyJoint noMark 421859 [⟨0,171⟩] = some 1057 :=
  (cut_octs 421859 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_103_0 key_103_1 rfl

theorem key_103_to_2 : joinScan keyJoint noMark 421859 [⟨0,256⟩] = some 1582 :=
  (cut_octs 421859 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_103_to_1 key_103_2 rfl

theorem key_103_to_3 : joinScan keyJoint noMark 421859 [⟨0,341⟩] = some 2107 :=
  (cut_octs 421859 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_103_to_2 key_103_3 rfl

theorem key_103_to_4 : joinScan keyJoint noMark 421859 [⟨0,427⟩] = some 2639 :=
  (cut_octs 421859 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_103_to_3 key_103_4 rfl

theorem key_103_to_5 : joinScan keyJoint noMark 421859 [⟨0,512⟩] = some 3199 :=
  (cut_octs 421859 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_103_to_4 key_103_5 rfl

/-- **Key piece 103,** the entry of the list `J7.pieces`. -/
theorem key_103 : PieceOK (pieceAt 103) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_103_to_5

end PriceKey
