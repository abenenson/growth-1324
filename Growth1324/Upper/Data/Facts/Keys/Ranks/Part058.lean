import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part056
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part057

/-! Key piece 18 of 128, ranks 76445 to 77812. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_018_4 : joinScan keyJoint noMark 76445 [⟨0,86⟩] = some 252 := by
  rw [key_quick]
  decide +kernel

theorem key_018_5 : joinScan keyJoint noMark 77133 [⟨0,85⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_018_to_1 : joinScan keyJoint noMark 73717 [⟨0,171⟩] = some 1197 :=
  (cut_octs 73717 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_018_0 key_018_1 rfl

theorem key_018_to_2 : joinScan keyJoint noMark 73717 [⟨0,256⟩] = some 1722 :=
  (cut_octs 73717 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_018_to_1 key_018_2 rfl

theorem key_018_to_3 : joinScan keyJoint noMark 73717 [⟨0,341⟩] = some 2247 :=
  (cut_octs 73717 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_018_to_2 key_018_3 rfl

theorem key_018_to_4 : joinScan keyJoint noMark 73717 [⟨0,427⟩] = some 2499 :=
  (cut_octs 73717 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_018_to_3 key_018_4 rfl

theorem key_018_to_5 : joinScan keyJoint noMark 73717 [⟨0,512⟩] = some 3024 :=
  (cut_octs 73717 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_018_to_4 key_018_5 rfl

/-- **Key piece 18,** the entry of the list `J7.pieces`. -/
theorem key_018 : PieceOK (pieceAt 18) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_018_to_5

end PriceKey
