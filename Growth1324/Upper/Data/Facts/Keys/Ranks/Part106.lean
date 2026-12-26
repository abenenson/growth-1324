import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part104
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part105

/-! Key piece 34 of 128, ranks 141973 to 143340. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_034_4 : joinScan keyJoint noMark 141973 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_034_5 : joinScan keyJoint noMark 142661 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_034_to_1 : joinScan keyJoint noMark 139245 [⟨0,171⟩] = some 861 :=
  (cut_octs 139245 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_034_0 key_034_1 rfl

theorem key_034_to_2 : joinScan keyJoint noMark 139245 [⟨0,256⟩] = some 1372 :=
  (cut_octs 139245 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_034_to_1 key_034_2 rfl

theorem key_034_to_3 : joinScan keyJoint noMark 139245 [⟨0,341⟩] = some 1897 :=
  (cut_octs 139245 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_034_to_2 key_034_3 rfl

theorem key_034_to_4 : joinScan keyJoint noMark 139245 [⟨0,427⟩] = some 2429 :=
  (cut_octs 139245 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_034_to_3 key_034_4 rfl

theorem key_034_to_5 : joinScan keyJoint noMark 139245 [⟨0,512⟩] = some 2940 :=
  (cut_octs 139245 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_034_to_4 key_034_5 rfl

/-- **Key piece 34,** the entry of the list `J7.pieces`. -/
theorem key_034 : PieceOK (pieceAt 34) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_034_to_5

end PriceKey
