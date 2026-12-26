import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part256
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part257

/-! Key piece 84 of 128, ranks 346771 to 348138. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_084_4 : joinScan keyJoint noMark 346771 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_084_5 : joinScan keyJoint noMark 347459 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_084_to_1 : joinScan keyJoint noMark 344043 [⟨0,171⟩] = some 903 :=
  (cut_octs 344043 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_084_0 key_084_1 rfl

theorem key_084_to_2 : joinScan keyJoint noMark 344043 [⟨0,256⟩] = some 1498 :=
  (cut_octs 344043 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_084_to_1 key_084_2 rfl

theorem key_084_to_3 : joinScan keyJoint noMark 344043 [⟨0,341⟩] = some 2093 :=
  (cut_octs 344043 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_084_to_2 key_084_3 rfl

theorem key_084_to_4 : joinScan keyJoint noMark 344043 [⟨0,427⟩] = some 2695 :=
  (cut_octs 344043 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_084_to_3 key_084_4 rfl

theorem key_084_to_5 : joinScan keyJoint noMark 344043 [⟨0,512⟩] = some 3290 :=
  (cut_octs 344043 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_084_to_4 key_084_5 rfl

/-- **Key piece 84,** the entry of the list `J7.pieces`. -/
theorem key_084 : PieceOK (pieceAt 84) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_084_to_5

end PriceKey
