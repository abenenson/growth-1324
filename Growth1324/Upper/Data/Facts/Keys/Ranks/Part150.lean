import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part148
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part149

/-! Key piece 48 of 128, ranks 199315 to 200682. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_048_4 : joinScan keyJoint noMark 199315 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_048_5 : joinScan keyJoint noMark 200003 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_048_to_1 : joinScan keyJoint noMark 196587 [⟨0,171⟩] = some 952 :=
  (cut_octs 196587 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_048_0 key_048_1 rfl

theorem key_048_to_2 : joinScan keyJoint noMark 196587 [⟨0,256⟩] = some 1372 :=
  (cut_octs 196587 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_048_to_1 key_048_2 rfl

theorem key_048_to_3 : joinScan keyJoint noMark 196587 [⟨0,341⟩] = some 1841 :=
  (cut_octs 196587 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_048_to_2 key_048_3 rfl

theorem key_048_to_4 : joinScan keyJoint noMark 196587 [⟨0,427⟩] = some 2324 :=
  (cut_octs 196587 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_048_to_3 key_048_4 rfl

theorem key_048_to_5 : joinScan keyJoint noMark 196587 [⟨0,512⟩] = some 2744 :=
  (cut_octs 196587 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_048_to_4 key_048_5 rfl

/-- **Key piece 48,** the entry of the list `J7.pieces`. -/
theorem key_048 : PieceOK (pieceAt 48) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_048_to_5

end PriceKey
