import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part053
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part054

/-! Key piece 17 of 128, ranks 72349 to 73716. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_017_4 : joinScan keyJoint noMark 72349 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_017_5 : joinScan keyJoint noMark 73037 [⟨0,85⟩] = some 553 := by
  rw [key_quick]
  decide +kernel

theorem key_017_to_1 : joinScan keyJoint noMark 69621 [⟨0,171⟩] = some 1043 :=
  (cut_octs 69621 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_017_0 key_017_1 rfl

theorem key_017_to_2 : joinScan keyJoint noMark 69621 [⟨0,256⟩] = some 1568 :=
  (cut_octs 69621 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_017_to_1 key_017_2 rfl

theorem key_017_to_3 : joinScan keyJoint noMark 69621 [⟨0,341⟩] = some 2079 :=
  (cut_octs 69621 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_017_to_2 key_017_3 rfl

theorem key_017_to_4 : joinScan keyJoint noMark 69621 [⟨0,427⟩] = some 2611 :=
  (cut_octs 69621 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_017_to_3 key_017_4 rfl

theorem key_017_to_5 : joinScan keyJoint noMark 69621 [⟨0,512⟩] = some 3164 :=
  (cut_octs 69621 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_017_to_4 key_017_5 rfl

/-- **Key piece 17,** the entry of the list `J7.pieces`. -/
theorem key_017 : PieceOK (pieceAt 17) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_017_to_5

end PriceKey
