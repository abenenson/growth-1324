import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part244
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part245

/-! Key piece 80 of 128, ranks 330387 to 331754. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_080_4 : joinScan keyJoint noMark 330387 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_080_5 : joinScan keyJoint noMark 331075 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_080_to_1 : joinScan keyJoint noMark 327659 [⟨0,171⟩] = some 1001 :=
  (cut_octs 327659 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_080_0 key_080_1 rfl

theorem key_080_to_2 : joinScan keyJoint noMark 327659 [⟨0,256⟩] = some 1596 :=
  (cut_octs 327659 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_080_to_1 key_080_2 rfl

theorem key_080_to_3 : joinScan keyJoint noMark 327659 [⟨0,341⟩] = some 2093 :=
  (cut_octs 327659 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_080_to_2 key_080_3 rfl

theorem key_080_to_4 : joinScan keyJoint noMark 327659 [⟨0,427⟩] = some 2597 :=
  (cut_octs 327659 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_080_to_3 key_080_4 rfl

theorem key_080_to_5 : joinScan keyJoint noMark 327659 [⟨0,512⟩] = some 3094 :=
  (cut_octs 327659 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_080_to_4 key_080_5 rfl

/-- **Key piece 80,** the entry of the list `J7.pieces`. -/
theorem key_080 : PieceOK (pieceAt 80) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_080_to_5

end PriceKey
