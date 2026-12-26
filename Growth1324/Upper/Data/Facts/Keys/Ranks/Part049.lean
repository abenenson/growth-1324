import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part047
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part048

/-! Key piece 15 of 128, ranks 64157 to 65524. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_015_4 : joinScan keyJoint noMark 64157 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_015_5 : joinScan keyJoint noMark 64845 [⟨0,85⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_015_to_1 : joinScan keyJoint noMark 61429 [⟨0,171⟩] = some 1043 :=
  (cut_octs 61429 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_015_0 key_015_1 rfl

theorem key_015_to_2 : joinScan keyJoint noMark 61429 [⟨0,256⟩] = some 1470 :=
  (cut_octs 61429 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_015_to_1 key_015_2 rfl

theorem key_015_to_3 : joinScan keyJoint noMark 61429 [⟨0,341⟩] = some 1883 :=
  (cut_octs 61429 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_015_to_2 key_015_3 rfl

theorem key_015_to_4 : joinScan keyJoint noMark 61429 [⟨0,427⟩] = some 2415 :=
  (cut_octs 61429 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_015_to_3 key_015_4 rfl

theorem key_015_to_5 : joinScan keyJoint noMark 61429 [⟨0,512⟩] = some 2842 :=
  (cut_octs 61429 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_015_to_4 key_015_5 rfl

/-- **Key piece 15,** the entry of the list `J7.pieces`. -/
theorem key_015 : PieceOK (pieceAt 15) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_015_to_5

end PriceKey
