import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part086
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part087

/-! Key piece 28 of 128, ranks 117397 to 118764. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_028_4 : joinScan keyJoint noMark 117397 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_028_5 : joinScan keyJoint noMark 118085 [⟨0,85⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_028_to_1 : joinScan keyJoint noMark 114669 [⟨0,171⟩] = some 945 :=
  (cut_octs 114669 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_028_0 key_028_1 rfl

theorem key_028_to_2 : joinScan keyJoint noMark 114669 [⟨0,256⟩] = some 1141 :=
  (cut_octs 114669 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_028_to_1 key_028_2 rfl

theorem key_028_to_3 : joinScan keyJoint noMark 114669 [⟨0,341⟩] = some 1498 :=
  (cut_octs 114669 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_028_to_2 key_028_3 rfl

theorem key_028_to_4 : joinScan keyJoint noMark 114669 [⟨0,427⟩] = some 1974 :=
  (cut_octs 114669 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_028_to_3 key_028_4 rfl

theorem key_028_to_5 : joinScan keyJoint noMark 114669 [⟨0,512⟩] = some 2450 :=
  (cut_octs 114669 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_028_to_4 key_028_5 rfl

/-- **Key piece 28,** the entry of the list `J7.pieces`. -/
theorem key_028 : PieceOK (pieceAt 28) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_028_to_5

end PriceKey
