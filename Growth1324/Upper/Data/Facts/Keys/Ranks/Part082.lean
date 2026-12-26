import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part080
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part081

/-! Key piece 26 of 128, ranks 109207 to 110574. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_026_4 : joinScan keyJoint noMark 109207 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_026_5 : joinScan keyJoint noMark 109895 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_026_to_1 : joinScan keyJoint noMark 106479 [⟨0,171⟩] = some 1043 :=
  (cut_octs 106479 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_026_0 key_026_1 rfl

theorem key_026_to_2 : joinScan keyJoint noMark 106479 [⟨0,256⟩] = some 1575 :=
  (cut_octs 106479 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_026_to_1 key_026_2 rfl

theorem key_026_to_3 : joinScan keyJoint noMark 106479 [⟨0,341⟩] = some 2100 :=
  (cut_octs 106479 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_026_to_2 key_026_3 rfl

theorem key_026_to_4 : joinScan keyJoint noMark 106479 [⟨0,427⟩] = some 2604 :=
  (cut_octs 106479 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_026_to_3 key_026_4 rfl

theorem key_026_to_5 : joinScan keyJoint noMark 106479 [⟨0,512⟩] = some 3199 :=
  (cut_octs 106479 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_026_to_4 key_026_5 rfl

/-- **Key piece 26,** the entry of the list `J7.pieces`. -/
theorem key_026 : PieceOK (pieceAt 26) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_026_to_5

end PriceKey
