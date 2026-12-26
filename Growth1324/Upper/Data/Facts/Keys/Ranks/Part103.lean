import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part101
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part102

/-! Key piece 33 of 128, ranks 137877 to 139244. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_033_4 : joinScan keyJoint noMark 137877 [⟨0,86⟩] = some 469 := by
  rw [key_quick]
  decide +kernel

theorem key_033_5 : joinScan keyJoint noMark 138565 [⟨0,85⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_033_to_1 : joinScan keyJoint noMark 135149 [⟨0,171⟩] = some 959 :=
  (cut_octs 135149 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_033_0 key_033_1 rfl

theorem key_033_to_2 : joinScan keyJoint noMark 135149 [⟨0,256⟩] = some 1372 :=
  (cut_octs 135149 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_033_to_1 key_033_2 rfl

theorem key_033_to_3 : joinScan keyJoint noMark 135149 [⟨0,341⟩] = some 1862 :=
  (cut_octs 135149 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_033_to_2 key_033_3 rfl

theorem key_033_to_4 : joinScan keyJoint noMark 135149 [⟨0,427⟩] = some 2331 :=
  (cut_octs 135149 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_033_to_3 key_033_4 rfl

theorem key_033_to_5 : joinScan keyJoint noMark 135149 [⟨0,512⟩] = some 2842 :=
  (cut_octs 135149 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_033_to_4 key_033_5 rfl

/-- **Key piece 33,** the entry of the list `J7.pieces`. -/
theorem key_033 : PieceOK (pieceAt 33) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_033_to_5

end PriceKey
