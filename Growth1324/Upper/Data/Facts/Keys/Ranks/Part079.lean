import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part077
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part078

/-! Key piece 25 of 128, ranks 105111 to 106478. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_025_4 : joinScan keyJoint noMark 105111 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_025_5 : joinScan keyJoint noMark 105799 [⟨0,85⟩] = some 441 := by
  rw [key_quick]
  decide +kernel

theorem key_025_to_1 : joinScan keyJoint noMark 102383 [⟨0,171⟩] = some 903 :=
  (cut_octs 102383 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_025_0 key_025_1 rfl

theorem key_025_to_2 : joinScan keyJoint noMark 102383 [⟨0,256⟩] = some 1421 :=
  (cut_octs 102383 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_025_to_1 key_025_2 rfl

theorem key_025_to_3 : joinScan keyJoint noMark 102383 [⟨0,341⟩] = some 1939 :=
  (cut_octs 102383 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_025_to_2 key_025_3 rfl

theorem key_025_to_4 : joinScan keyJoint noMark 102383 [⟨0,427⟩] = some 2471 :=
  (cut_octs 102383 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_025_to_3 key_025_4 rfl

theorem key_025_to_5 : joinScan keyJoint noMark 102383 [⟨0,512⟩] = some 2912 :=
  (cut_octs 102383 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_025_to_4 key_025_5 rfl

/-- **Key piece 25,** the entry of the list `J7.pieces`. -/
theorem key_025 : PieceOK (pieceAt 25) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_025_to_5

end PriceKey
