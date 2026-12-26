import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part202
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part203

/-! Key piece 66 of 128, ranks 273043 to 274410. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_066_4 : joinScan keyJoint noMark 273043 [⟨0,86⟩] = some 427 := by
  rw [key_quick]
  decide +kernel

theorem key_066_5 : joinScan keyJoint noMark 273731 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_066_to_1 : joinScan keyJoint noMark 270315 [⟨0,171⟩] = some 847 :=
  (cut_octs 270315 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_066_0 key_066_1 rfl

theorem key_066_to_2 : joinScan keyJoint noMark 270315 [⟨0,256⟩] = some 1372 :=
  (cut_octs 270315 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_066_to_1 key_066_2 rfl

theorem key_066_to_3 : joinScan keyJoint noMark 270315 [⟨0,341⟩] = some 1792 :=
  (cut_octs 270315 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_066_to_2 key_066_3 rfl

theorem key_066_to_4 : joinScan keyJoint noMark 270315 [⟨0,427⟩] = some 2219 :=
  (cut_octs 270315 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_066_to_3 key_066_4 rfl

theorem key_066_to_5 : joinScan keyJoint noMark 270315 [⟨0,512⟩] = some 2744 :=
  (cut_octs 270315 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_066_to_4 key_066_5 rfl

/-- **Key piece 66,** the entry of the list `J7.pieces`. -/
theorem key_066 : PieceOK (pieceAt 66) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_066_to_5

end PriceKey
