import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part110
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part111

/-! Key piece 36 of 128, ranks 150165 to 151532. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_036_4 : joinScan keyJoint noMark 150165 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_036_5 : joinScan keyJoint noMark 150853 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_036_to_1 : joinScan keyJoint noMark 147437 [⟨0,171⟩] = some 1057 :=
  (cut_octs 147437 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_036_0 key_036_1 rfl

theorem key_036_to_2 : joinScan keyJoint noMark 147437 [⟨0,256⟩] = some 1582 :=
  (cut_octs 147437 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_036_to_1 key_036_2 rfl

theorem key_036_to_3 : joinScan keyJoint noMark 147437 [⟨0,341⟩] = some 2142 :=
  (cut_octs 147437 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_036_to_2 key_036_3 rfl

theorem key_036_to_4 : joinScan keyJoint noMark 147437 [⟨0,427⟩] = some 2646 :=
  (cut_octs 147437 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_036_to_3 key_036_4 rfl

theorem key_036_to_5 : joinScan keyJoint noMark 147437 [⟨0,512⟩] = some 3143 :=
  (cut_octs 147437 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_036_to_4 key_036_5 rfl

/-- **Key piece 36,** the entry of the list `J7.pieces`. -/
theorem key_036 : PieceOK (pieceAt 36) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_036_to_5

end PriceKey
