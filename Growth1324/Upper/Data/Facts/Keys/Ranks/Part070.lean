import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part068
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part069

/-! Key piece 22 of 128, ranks 92829 to 94196. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_022_4 : joinScan keyJoint noMark 92829 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_022_5 : joinScan keyJoint noMark 93517 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_022_to_1 : joinScan keyJoint noMark 90101 [⟨0,171⟩] = some 1197 :=
  (cut_octs 90101 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_022_0 key_022_1 rfl

theorem key_022_to_2 : joinScan keyJoint noMark 90101 [⟨0,256⟩] = some 1792 :=
  (cut_octs 90101 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_022_to_1 key_022_2 rfl

theorem key_022_to_3 : joinScan keyJoint noMark 90101 [⟨0,341⟩] = some 2387 :=
  (cut_octs 90101 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_022_to_2 key_022_3 rfl

theorem key_022_to_4 : joinScan keyJoint noMark 90101 [⟨0,427⟩] = some 2989 :=
  (cut_octs 90101 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_022_to_3 key_022_4 rfl

theorem key_022_to_5 : joinScan keyJoint noMark 90101 [⟨0,512⟩] = some 3584 :=
  (cut_octs 90101 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_022_to_4 key_022_5 rfl

/-- **Key piece 22,** the entry of the list `J7.pieces`. -/
theorem key_022 : PieceOK (pieceAt 22) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_022_to_5

end PriceKey
