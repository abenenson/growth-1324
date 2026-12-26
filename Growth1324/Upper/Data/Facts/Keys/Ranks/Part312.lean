import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part310
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part311

/-! Key piece 102 of 128, ranks 420491 to 421858. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_102_4 : joinScan keyJoint noMark 420491 [⟨0,86⟩] = some 266 := by
  rw [key_quick]
  decide +kernel

theorem key_102_5 : joinScan keyJoint noMark 421179 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_102_to_1 : joinScan keyJoint noMark 417763 [⟨0,171⟩] = some 1043 :=
  (cut_octs 417763 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_102_0 key_102_1 rfl

theorem key_102_to_2 : joinScan keyJoint noMark 417763 [⟨0,256⟩] = some 1596 :=
  (cut_octs 417763 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_102_to_1 key_102_2 rfl

theorem key_102_to_3 : joinScan keyJoint noMark 417763 [⟨0,341⟩] = some 2142 :=
  (cut_octs 417763 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_102_to_2 key_102_3 rfl

theorem key_102_to_4 : joinScan keyJoint noMark 417763 [⟨0,427⟩] = some 2408 :=
  (cut_octs 417763 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_102_to_3 key_102_4 rfl

theorem key_102_to_5 : joinScan keyJoint noMark 417763 [⟨0,512⟩] = some 2933 :=
  (cut_octs 417763 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_102_to_4 key_102_5 rfl

/-- **Key piece 102,** the entry of the list `J7.pieces`. -/
theorem key_102 : PieceOK (pieceAt 102) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_102_to_5

end PriceKey
