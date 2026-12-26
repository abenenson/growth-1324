import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part250
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part251

/-! Key piece 82 of 128, ranks 338579 to 339946. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_082_4 : joinScan keyJoint noMark 338579 [⟨0,86⟩] = some 602 := by
  rw [key_quick]
  decide +kernel

theorem key_082_5 : joinScan keyJoint noMark 339267 [⟨0,85⟩] = some 301 := by
  rw [key_quick]
  decide +kernel

theorem key_082_to_1 : joinScan keyJoint noMark 335851 [⟨0,171⟩] = some 1001 :=
  (cut_octs 335851 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_082_0 key_082_1 rfl

theorem key_082_to_2 : joinScan keyJoint noMark 335851 [⟨0,256⟩] = some 1596 :=
  (cut_octs 335851 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_082_to_1 key_082_2 rfl

theorem key_082_to_3 : joinScan keyJoint noMark 335851 [⟨0,341⟩] = some 2191 :=
  (cut_octs 335851 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_082_to_2 key_082_3 rfl

theorem key_082_to_4 : joinScan keyJoint noMark 335851 [⟨0,427⟩] = some 2793 :=
  (cut_octs 335851 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_082_to_3 key_082_4 rfl

theorem key_082_to_5 : joinScan keyJoint noMark 335851 [⟨0,512⟩] = some 3094 :=
  (cut_octs 335851 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_082_to_4 key_082_5 rfl

/-- **Key piece 82,** the entry of the list `J7.pieces`. -/
theorem key_082 : PieceOK (pieceAt 82) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_082_to_5

end PriceKey
