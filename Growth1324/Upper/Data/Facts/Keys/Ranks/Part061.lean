import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part059
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part060

/-! Key piece 19 of 128, ranks 80541 to 81908. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_019_4 : joinScan keyJoint noMark 80541 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_019_5 : joinScan keyJoint noMark 81229 [⟨0,85⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_019_to_1 : joinScan keyJoint noMark 77813 [⟨0,171⟩] = some 1057 :=
  (cut_octs 77813 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_019_0 key_019_1 rfl

theorem key_019_to_2 : joinScan keyJoint noMark 77813 [⟨0,256⟩] = some 1582 :=
  (cut_octs 77813 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_019_to_1 key_019_2 rfl

theorem key_019_to_3 : joinScan keyJoint noMark 77813 [⟨0,341⟩] = some 2107 :=
  (cut_octs 77813 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_019_to_2 key_019_3 rfl

theorem key_019_to_4 : joinScan keyJoint noMark 77813 [⟨0,427⟩] = some 2639 :=
  (cut_octs 77813 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_019_to_3 key_019_4 rfl

theorem key_019_to_5 : joinScan keyJoint noMark 77813 [⟨0,512⟩] = some 3143 :=
  (cut_octs 77813 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_019_to_4 key_019_5 rfl

/-- **Key piece 19,** the entry of the list `J7.pieces`. -/
theorem key_019 : PieceOK (pieceAt 19) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_019_to_5

end PriceKey
