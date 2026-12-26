import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part127
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part128

/-! Key piece 41 of 128, ranks 170643 to 172010. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_041_4 : joinScan keyJoint noMark 170643 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_041_5 : joinScan keyJoint noMark 171331 [⟨0,85⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_041_to_1 : joinScan keyJoint noMark 167915 [⟨0,171⟩] = some 1190 :=
  (cut_octs 167915 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_041_0 key_041_1 rfl

theorem key_041_to_2 : joinScan keyJoint noMark 167915 [⟨0,256⟩] = some 1708 :=
  (cut_octs 167915 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_041_to_1 key_041_2 rfl

theorem key_041_to_3 : joinScan keyJoint noMark 167915 [⟨0,341⟩] = some 2226 :=
  (cut_octs 167915 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_041_to_2 key_041_3 rfl

theorem key_041_to_4 : joinScan keyJoint noMark 167915 [⟨0,427⟩] = some 2758 :=
  (cut_octs 167915 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_041_to_3 key_041_4 rfl

theorem key_041_to_5 : joinScan keyJoint noMark 167915 [⟨0,512⟩] = some 3227 :=
  (cut_octs 167915 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_041_to_4 key_041_5 rfl

/-- **Key piece 41,** the entry of the list `J7.pieces`. -/
theorem key_041 : PieceOK (pieceAt 41) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_041_to_5

end PriceKey
