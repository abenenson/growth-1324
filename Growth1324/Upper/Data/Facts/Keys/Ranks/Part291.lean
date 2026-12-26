import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part289
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part290

/-! Key piece 95 of 128, ranks 391819 to 393186. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_095_4 : joinScan keyJoint noMark 391819 [⟨0,86⟩] = some 175 := by
  rw [key_quick]
  decide +kernel

theorem key_095_5 : joinScan keyJoint noMark 392507 [⟨0,85⟩] = some 385 := by
  rw [key_quick]
  decide +kernel

theorem key_095_to_1 : joinScan keyJoint noMark 389091 [⟨0,171⟩] = some 1155 :=
  (cut_octs 389091 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_095_0 key_095_1 rfl

theorem key_095_to_2 : joinScan keyJoint noMark 389091 [⟨0,256⟩] = some 1631 :=
  (cut_octs 389091 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_095_to_1 key_095_2 rfl

theorem key_095_to_3 : joinScan keyJoint noMark 389091 [⟨0,341⟩] = some 2100 :=
  (cut_octs 389091 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_095_to_2 key_095_3 rfl

theorem key_095_to_4 : joinScan keyJoint noMark 389091 [⟨0,427⟩] = some 2275 :=
  (cut_octs 389091 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_095_to_3 key_095_4 rfl

theorem key_095_to_5 : joinScan keyJoint noMark 389091 [⟨0,512⟩] = some 2660 :=
  (cut_octs 389091 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_095_to_4 key_095_5 rfl

/-- **Key piece 95,** the entry of the list `J7.pieces`. -/
theorem key_095 : PieceOK (pieceAt 95) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_095_to_5

end PriceKey
