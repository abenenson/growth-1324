import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part026
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part027

/-! Key piece 8 of 128, ranks 35485 to 36852. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_008_4 : joinScan keyJoint noMark 35485 [⟨0,86⟩] = some 287 := by
  rw [key_quick]
  decide +kernel

theorem key_008_5 : joinScan keyJoint noMark 36173 [⟨0,85⟩] = some 322 := by
  rw [key_quick]
  decide +kernel

theorem key_008_to_1 : joinScan keyJoint noMark 32757 [⟨0,171⟩] = some 952 :=
  (cut_octs 32757 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_008_0 key_008_1 rfl

theorem key_008_to_2 : joinScan keyJoint noMark 32757 [⟨0,256⟩] = some 1421 :=
  (cut_octs 32757 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_008_to_1 key_008_2 rfl

theorem key_008_to_3 : joinScan keyJoint noMark 32757 [⟨0,341⟩] = some 1841 :=
  (cut_octs 32757 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_008_to_2 key_008_3 rfl

theorem key_008_to_4 : joinScan keyJoint noMark 32757 [⟨0,427⟩] = some 2128 :=
  (cut_octs 32757 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_008_to_3 key_008_4 rfl

theorem key_008_to_5 : joinScan keyJoint noMark 32757 [⟨0,512⟩] = some 2450 :=
  (cut_octs 32757 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_008_to_4 key_008_5 rfl

/-- **Key piece 8,** the entry of the list `J7.pieces`. -/
theorem key_008 : PieceOK (pieceAt 8) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_008_to_5

end PriceKey
