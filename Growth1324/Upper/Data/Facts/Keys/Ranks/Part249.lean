import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part247
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part248

/-! Key piece 81 of 128, ranks 334483 to 335850. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_081_4 : joinScan keyJoint noMark 334483 [⟨0,86⟩] = some 595 := by
  rw [key_quick]
  decide +kernel

theorem key_081_5 : joinScan keyJoint noMark 335171 [⟨0,85⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_081_to_1 : joinScan keyJoint noMark 331755 [⟨0,171⟩] = some 1099 :=
  (cut_octs 331755 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_081_0 key_081_1 rfl

theorem key_081_to_2 : joinScan keyJoint noMark 331755 [⟨0,256⟩] = some 1596 :=
  (cut_octs 331755 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_081_to_1 key_081_2 rfl

theorem key_081_to_3 : joinScan keyJoint noMark 331755 [⟨0,341⟩] = some 2093 :=
  (cut_octs 331755 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_081_to_2 key_081_3 rfl

theorem key_081_to_4 : joinScan keyJoint noMark 331755 [⟨0,427⟩] = some 2688 :=
  (cut_octs 331755 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_081_to_3 key_081_4 rfl

theorem key_081_to_5 : joinScan keyJoint noMark 331755 [⟨0,512⟩] = some 3192 :=
  (cut_octs 331755 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_081_to_4 key_081_5 rfl

/-- **Key piece 81,** the entry of the list `J7.pieces`. -/
theorem key_081 : PieceOK (pieceAt 81) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_081_to_5

end PriceKey
