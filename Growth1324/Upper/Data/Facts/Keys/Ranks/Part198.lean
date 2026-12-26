import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part196
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part197

/-! Key piece 64 of 128, ranks 264851 to 266218. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_064_4 : joinScan keyJoint noMark 264851 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_064_5 : joinScan keyJoint noMark 265539 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_064_to_1 : joinScan keyJoint noMark 262123 [⟨0,171⟩] = some 721 :=
  (cut_octs 262123 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_064_0 key_064_1 rfl

theorem key_064_to_2 : joinScan keyJoint noMark 262123 [⟨0,256⟩] = some 1246 :=
  (cut_octs 262123 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_064_to_1 key_064_2 rfl

theorem key_064_to_3 : joinScan keyJoint noMark 262123 [⟨0,341⟩] = some 1666 :=
  (cut_octs 262123 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_064_to_2 key_064_3 rfl

theorem key_064_to_4 : joinScan keyJoint noMark 262123 [⟨0,427⟩] = some 2093 :=
  (cut_octs 262123 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_064_to_3 key_064_4 rfl

theorem key_064_to_5 : joinScan keyJoint noMark 262123 [⟨0,512⟩] = some 2618 :=
  (cut_octs 262123 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_064_to_4 key_064_5 rfl

/-- **Key piece 64,** the entry of the list `J7.pieces`. -/
theorem key_064 : PieceOK (pieceAt 64) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_064_to_5

end PriceKey
