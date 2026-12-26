import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part199
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part200

/-! Key piece 65 of 128, ranks 268947 to 270314. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_065_4 : joinScan keyJoint noMark 268947 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_065_5 : joinScan keyJoint noMark 269635 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_065_to_1 : joinScan keyJoint noMark 266219 [⟨0,171⟩] = some 847 :=
  (cut_octs 266219 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_065_0 key_065_1 rfl

theorem key_065_to_2 : joinScan keyJoint noMark 266219 [⟨0,256⟩] = some 1372 :=
  (cut_octs 266219 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_065_to_1 key_065_2 rfl

theorem key_065_to_3 : joinScan keyJoint noMark 266219 [⟨0,341⟩] = some 1792 :=
  (cut_octs 266219 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_065_to_2 key_065_3 rfl

theorem key_065_to_4 : joinScan keyJoint noMark 266219 [⟨0,427⟩] = some 2219 :=
  (cut_octs 266219 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_065_to_3 key_065_4 rfl

theorem key_065_to_5 : joinScan keyJoint noMark 266219 [⟨0,512⟩] = some 2744 :=
  (cut_octs 266219 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_065_to_4 key_065_5 rfl

/-- **Key piece 65,** the entry of the list `J7.pieces`. -/
theorem key_065 : PieceOK (pieceAt 65) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_065_to_5

end PriceKey
