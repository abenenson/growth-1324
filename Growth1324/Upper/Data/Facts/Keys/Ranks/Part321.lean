import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part319
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part320

/-! Key piece 105 of 128, ranks 432779 to 434146. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_105_4 : joinScan keyJoint noMark 432779 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_105_5 : joinScan keyJoint noMark 433467 [⟨0,85⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_105_to_1 : joinScan keyJoint noMark 430051 [⟨0,171⟩] = some 1197 :=
  (cut_octs 430051 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_105_0 key_105_1 rfl

theorem key_105_to_2 : joinScan keyJoint noMark 430051 [⟨0,256⟩] = some 1792 :=
  (cut_octs 430051 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_105_to_1 key_105_2 rfl

theorem key_105_to_3 : joinScan keyJoint noMark 430051 [⟨0,341⟩] = some 2387 :=
  (cut_octs 430051 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_105_to_2 key_105_3 rfl

theorem key_105_to_4 : joinScan keyJoint noMark 430051 [⟨0,427⟩] = some 2989 :=
  (cut_octs 430051 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_105_to_3 key_105_4 rfl

theorem key_105_to_5 : joinScan keyJoint noMark 430051 [⟨0,512⟩] = some 3584 :=
  (cut_octs 430051 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_105_to_4 key_105_5 rfl

/-- **Key piece 105,** the entry of the list `J7.pieces`. -/
theorem key_105 : PieceOK (pieceAt 105) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_105_to_5

end PriceKey
