import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part050
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part051

/-! Key piece 16 of 128, ranks 68253 to 69620. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_016_4 : joinScan keyJoint noMark 68253 [⟨0,86⟩] = some 336 := by
  rw [key_quick]
  decide +kernel

theorem key_016_5 : joinScan keyJoint noMark 68941 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_016_to_1 : joinScan keyJoint noMark 65525 [⟨0,171⟩] = some 945 :=
  (cut_octs 65525 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_016_0 key_016_1 rfl

theorem key_016_to_2 : joinScan keyJoint noMark 65525 [⟨0,256⟩] = some 1470 :=
  (cut_octs 65525 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_016_to_1 key_016_2 rfl

theorem key_016_to_3 : joinScan keyJoint noMark 65525 [⟨0,341⟩] = some 1981 :=
  (cut_octs 65525 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_016_to_2 key_016_3 rfl

theorem key_016_to_4 : joinScan keyJoint noMark 65525 [⟨0,427⟩] = some 2317 :=
  (cut_octs 65525 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_016_to_3 key_016_4 rfl

theorem key_016_to_5 : joinScan keyJoint noMark 65525 [⟨0,512⟩] = some 2842 :=
  (cut_octs 65525 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_016_to_4 key_016_5 rfl

/-- **Key piece 16,** the entry of the list `J7.pieces`. -/
theorem key_016 : PieceOK (pieceAt 16) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_016_to_5

end PriceKey
