import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part223
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part224

/-! Key piece 73 of 128, ranks 301715 to 303082. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_073_4 : joinScan keyJoint noMark 301715 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_073_5 : joinScan keyJoint noMark 302403 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_073_to_1 : joinScan keyJoint noMark 298987 [⟨0,171⟩] = some 1057 :=
  (cut_octs 298987 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_073_0 key_073_1 rfl

theorem key_073_to_2 : joinScan keyJoint noMark 298987 [⟨0,256⟩] = some 1491 :=
  (cut_octs 298987 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_073_to_1 key_073_2 rfl

theorem key_073_to_3 : joinScan keyJoint noMark 298987 [⟨0,341⟩] = some 1862 :=
  (cut_octs 298987 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_073_to_2 key_073_3 rfl

theorem key_073_to_4 : joinScan keyJoint noMark 298987 [⟨0,427⟩] = some 2394 :=
  (cut_octs 298987 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_073_to_3 key_073_4 rfl

theorem key_073_to_5 : joinScan keyJoint noMark 298987 [⟨0,512⟩] = some 2919 :=
  (cut_octs 298987 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_073_to_4 key_073_5 rfl

/-- **Key piece 73,** the entry of the list `J7.pieces`. -/
theorem key_073 : PieceOK (pieceAt 73) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_073_to_5

end PriceKey
