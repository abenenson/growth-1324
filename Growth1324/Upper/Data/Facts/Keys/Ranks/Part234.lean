import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part232
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part233

/-! Key piece 76 of 128, ranks 314003 to 315370. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_076_4 : joinScan keyJoint noMark 314003 [⟨0,86⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_076_5 : joinScan keyJoint noMark 314691 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_076_to_1 : joinScan keyJoint noMark 311275 [⟨0,171⟩] = some 1057 :=
  (cut_octs 311275 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_076_0 key_076_1 rfl

theorem key_076_to_2 : joinScan keyJoint noMark 311275 [⟨0,256⟩] = some 1582 :=
  (cut_octs 311275 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_076_to_1 key_076_2 rfl

theorem key_076_to_3 : joinScan keyJoint noMark 311275 [⟨0,341⟩] = some 2107 :=
  (cut_octs 311275 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_076_to_2 key_076_3 rfl

theorem key_076_to_4 : joinScan keyJoint noMark 311275 [⟨0,427⟩] = some 2604 :=
  (cut_octs 311275 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_076_to_3 key_076_4 rfl

theorem key_076_to_5 : joinScan keyJoint noMark 311275 [⟨0,512⟩] = some 3129 :=
  (cut_octs 311275 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_076_to_4 key_076_5 rfl

/-- **Key piece 76,** the entry of the list `J7.pieces`. -/
theorem key_076 : PieceOK (pieceAt 76) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_076_to_5

end PriceKey
