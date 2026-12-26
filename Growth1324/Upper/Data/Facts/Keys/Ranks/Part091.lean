import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part089
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part090

/-! Key piece 29 of 128, ranks 121493 to 122860. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_029_4 : joinScan keyJoint noMark 121493 [⟨0,86⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_029_5 : joinScan keyJoint noMark 122181 [⟨0,85⟩] = some 476 := by
  rw [key_quick]
  decide +kernel

theorem key_029_to_1 : joinScan keyJoint noMark 118765 [⟨0,171⟩] = some 896 :=
  (cut_octs 118765 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_029_0 key_029_1 rfl

theorem key_029_to_2 : joinScan keyJoint noMark 118765 [⟨0,256⟩] = some 1372 :=
  (cut_octs 118765 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_029_to_1 key_029_2 rfl

theorem key_029_to_3 : joinScan keyJoint noMark 118765 [⟨0,341⟩] = some 1792 :=
  (cut_octs 118765 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_029_to_2 key_029_3 rfl

theorem key_029_to_4 : joinScan keyJoint noMark 118765 [⟨0,427⟩] = some 2268 :=
  (cut_octs 118765 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_029_to_3 key_029_4 rfl

theorem key_029_to_5 : joinScan keyJoint noMark 118765 [⟨0,512⟩] = some 2744 :=
  (cut_octs 118765 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_029_to_4 key_029_5 rfl

/-- **Key piece 29,** the entry of the list `J7.pieces`. -/
theorem key_029 : PieceOK (pieceAt 29) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_029_to_5

end PriceKey
