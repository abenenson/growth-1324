import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part012
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part013

/-! Key piece 4 of 128, ranks 19103 to 20470. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_004_4 : joinScan keyJoint noMark 19103 [⟨0,86⟩] = some 511 := by
  rw [key_quick]
  decide +kernel

theorem key_004_5 : joinScan keyJoint noMark 19791 [⟨0,85⟩] = some 588 := by
  rw [key_quick]
  decide +kernel

theorem key_004_to_1 : joinScan keyJoint noMark 16375 [⟨0,171⟩] = some 1099 :=
  (cut_octs 16375 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_004_0 key_004_1 rfl

theorem key_004_to_2 : joinScan keyJoint noMark 16375 [⟨0,256⟩] = some 1624 :=
  (cut_octs 16375 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_004_to_1 key_004_2 rfl

theorem key_004_to_3 : joinScan keyJoint noMark 16375 [⟨0,341⟩] = some 2149 :=
  (cut_octs 16375 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_004_to_2 key_004_3 rfl

theorem key_004_to_4 : joinScan keyJoint noMark 16375 [⟨0,427⟩] = some 2660 :=
  (cut_octs 16375 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_004_to_3 key_004_4 rfl

theorem key_004_to_5 : joinScan keyJoint noMark 16375 [⟨0,512⟩] = some 3248 :=
  (cut_octs 16375 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_004_to_4 key_004_5 rfl

/-- **Key piece 4,** the entry of the list `J7.pieces`. -/
theorem key_004 : PieceOK (pieceAt 4) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_004_to_5

end PriceKey
