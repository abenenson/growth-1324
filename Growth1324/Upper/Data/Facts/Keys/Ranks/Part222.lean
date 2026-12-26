import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part220
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part221

/-! Key piece 72 of 128, ranks 297619 to 298986. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_072_4 : joinScan keyJoint noMark 297619 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_072_5 : joinScan keyJoint noMark 298307 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_072_to_1 : joinScan keyJoint noMark 294891 [⟨0,171⟩] = some 1043 :=
  (cut_octs 294891 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_072_0 key_072_1 rfl

theorem key_072_to_2 : joinScan keyJoint noMark 294891 [⟨0,256⟩] = some 1568 :=
  (cut_octs 294891 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_072_to_1 key_072_2 rfl

theorem key_072_to_3 : joinScan keyJoint noMark 294891 [⟨0,341⟩] = some 2093 :=
  (cut_octs 294891 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_072_to_2 key_072_3 rfl

theorem key_072_to_4 : joinScan keyJoint noMark 294891 [⟨0,427⟩] = some 2695 :=
  (cut_octs 294891 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_072_to_3 key_072_4 rfl

theorem key_072_to_5 : joinScan keyJoint noMark 294891 [⟨0,512⟩] = some 3290 :=
  (cut_octs 294891 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_072_to_4 key_072_5 rfl

/-- **Key piece 72,** the entry of the list `J7.pieces`. -/
theorem key_072 : PieceOK (pieceAt 72) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_072_to_5

end PriceKey
