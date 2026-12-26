import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part214
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part215

/-! Key piece 70 of 128, ranks 289427 to 290794. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_070_4 : joinScan keyJoint noMark 289427 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_070_5 : joinScan keyJoint noMark 290115 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_070_to_1 : joinScan keyJoint noMark 286699 [⟨0,171⟩] = some 1043 :=
  (cut_octs 286699 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_070_0 key_070_1 rfl

theorem key_070_to_2 : joinScan keyJoint noMark 286699 [⟨0,256⟩] = some 1568 :=
  (cut_octs 286699 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_070_to_1 key_070_2 rfl

theorem key_070_to_3 : joinScan keyJoint noMark 286699 [⟨0,341⟩] = some 2086 :=
  (cut_octs 286699 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_070_to_2 key_070_3 rfl

theorem key_070_to_4 : joinScan keyJoint noMark 286699 [⟨0,427⟩] = some 2611 :=
  (cut_octs 286699 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_070_to_3 key_070_4 rfl

theorem key_070_to_5 : joinScan keyJoint noMark 286699 [⟨0,512⟩] = some 3136 :=
  (cut_octs 286699 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_070_to_4 key_070_5 rfl

/-- **Key piece 70,** the entry of the list `J7.pieces`. -/
theorem key_070 : PieceOK (pieceAt 70) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_070_to_5

end PriceKey
