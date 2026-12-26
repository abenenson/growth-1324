import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part095
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part096

/-! Key piece 31 of 128, ranks 129685 to 131052. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_031_4 : joinScan keyJoint noMark 129685 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_031_5 : joinScan keyJoint noMark 130373 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_031_to_1 : joinScan keyJoint noMark 126957 [⟨0,171⟩] = some 1043 :=
  (cut_octs 126957 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_031_0 key_031_1 rfl

theorem key_031_to_2 : joinScan keyJoint noMark 126957 [⟨0,256⟩] = some 1323 :=
  (cut_octs 126957 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_031_to_1 key_031_2 rfl

theorem key_031_to_3 : joinScan keyJoint noMark 126957 [⟨0,341⟩] = some 1841 :=
  (cut_octs 126957 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_031_to_2 key_031_3 rfl

theorem key_031_to_4 : joinScan keyJoint noMark 126957 [⟨0,427⟩] = some 2366 :=
  (cut_octs 126957 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_031_to_3 key_031_4 rfl

theorem key_031_to_5 : joinScan keyJoint noMark 126957 [⟨0,512⟩] = some 2891 :=
  (cut_octs 126957 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_031_to_4 key_031_5 rfl

/-- **Key piece 31,** the entry of the list `J7.pieces`. -/
theorem key_031 : PieceOK (pieceAt 31) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_031_to_5

end PriceKey
