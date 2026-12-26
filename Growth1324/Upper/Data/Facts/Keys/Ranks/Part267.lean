import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part265
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part266

/-! Key piece 87 of 128, ranks 359059 to 360426. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_087_4 : joinScan keyJoint noMark 359059 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_087_5 : joinScan keyJoint noMark 359747 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_087_to_1 : joinScan keyJoint noMark 356331 [⟨0,171⟩] = some 1197 :=
  (cut_octs 356331 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_087_0 key_087_1 rfl

theorem key_087_to_2 : joinScan keyJoint noMark 356331 [⟨0,256⟩] = some 1792 :=
  (cut_octs 356331 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_087_to_1 key_087_2 rfl

theorem key_087_to_3 : joinScan keyJoint noMark 356331 [⟨0,341⟩] = some 2387 :=
  (cut_octs 356331 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_087_to_2 key_087_3 rfl

theorem key_087_to_4 : joinScan keyJoint noMark 356331 [⟨0,427⟩] = some 2989 :=
  (cut_octs 356331 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_087_to_3 key_087_4 rfl

theorem key_087_to_5 : joinScan keyJoint noMark 356331 [⟨0,512⟩] = some 3584 :=
  (cut_octs 356331 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_087_to_4 key_087_5 rfl

/-- **Key piece 87,** the entry of the list `J7.pieces`. -/
theorem key_087 : PieceOK (pieceAt 87) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_087_to_5

end PriceKey
