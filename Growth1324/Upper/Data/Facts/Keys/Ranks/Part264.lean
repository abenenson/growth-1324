import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part262
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part263

/-! Key piece 86 of 128, ranks 354963 to 356330. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_086_4 : joinScan keyJoint noMark 354963 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_086_5 : joinScan keyJoint noMark 355651 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_086_to_1 : joinScan keyJoint noMark 352235 [⟨0,171⟩] = some 1197 :=
  (cut_octs 352235 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_086_0 key_086_1 rfl

theorem key_086_to_2 : joinScan keyJoint noMark 352235 [⟨0,256⟩] = some 1792 :=
  (cut_octs 352235 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_086_to_1 key_086_2 rfl

theorem key_086_to_3 : joinScan keyJoint noMark 352235 [⟨0,341⟩] = some 2387 :=
  (cut_octs 352235 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_086_to_2 key_086_3 rfl

theorem key_086_to_4 : joinScan keyJoint noMark 352235 [⟨0,427⟩] = some 2989 :=
  (cut_octs 352235 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_086_to_3 key_086_4 rfl

theorem key_086_to_5 : joinScan keyJoint noMark 352235 [⟨0,512⟩] = some 3584 :=
  (cut_octs 352235 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_086_to_4 key_086_5 rfl

/-- **Key piece 86,** the entry of the list `J7.pieces`. -/
theorem key_086 : PieceOK (pieceAt 86) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_086_to_5

end PriceKey
