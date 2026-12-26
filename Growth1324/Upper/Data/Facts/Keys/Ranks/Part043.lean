import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part041
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part042

/-! Key piece 13 of 128, ranks 55965 to 57332. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_013_4 : joinScan keyJoint noMark 55965 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_013_5 : joinScan keyJoint noMark 56653 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_013_to_1 : joinScan keyJoint noMark 53237 [⟨0,171⟩] = some 1050 :=
  (cut_octs 53237 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_013_0 key_013_1 rfl

theorem key_013_to_2 : joinScan keyJoint noMark 53237 [⟨0,256⟩] = some 1568 :=
  (cut_octs 53237 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_013_to_1 key_013_2 rfl

theorem key_013_to_3 : joinScan keyJoint noMark 53237 [⟨0,341⟩] = some 2086 :=
  (cut_octs 53237 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_013_to_2 key_013_3 rfl

theorem key_013_to_4 : joinScan keyJoint noMark 53237 [⟨0,427⟩] = some 2618 :=
  (cut_octs 53237 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_013_to_3 key_013_4 rfl

theorem key_013_to_5 : joinScan keyJoint noMark 53237 [⟨0,512⟩] = some 3136 :=
  (cut_octs 53237 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_013_to_4 key_013_5 rfl

/-- **Key piece 13,** the entry of the list `J7.pieces`. -/
theorem key_013 : PieceOK (pieceAt 13) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_013_to_5

end PriceKey
