import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part193
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part194

/-! Key piece 63 of 128, ranks 260755 to 262122. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_063_4 : joinScan keyJoint noMark 260755 [⟨0,86⟩] = some 392 := by
  rw [key_quick]
  decide +kernel

theorem key_063_5 : joinScan keyJoint noMark 261443 [⟨0,85⟩] = some 0 := by
  rw [key_quick]
  decide +kernel

theorem key_063_to_1 : joinScan keyJoint noMark 258027 [⟨0,171⟩] = some 945 :=
  (cut_octs 258027 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_063_0 key_063_1 rfl

theorem key_063_to_2 : joinScan keyJoint noMark 258027 [⟨0,256⟩] = some 1470 :=
  (cut_octs 258027 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_063_to_1 key_063_2 rfl

theorem key_063_to_3 : joinScan keyJoint noMark 258027 [⟨0,341⟩] = some 1890 :=
  (cut_octs 258027 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_063_to_2 key_063_3 rfl

theorem key_063_to_4 : joinScan keyJoint noMark 258027 [⟨0,427⟩] = some 2282 :=
  (cut_octs 258027 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_063_to_3 key_063_4 rfl

theorem key_063_to_5 : joinScan keyJoint noMark 258027 [⟨0,512⟩] = some 2282 :=
  (cut_octs 258027 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_063_to_4 key_063_5 rfl

/-- **Key piece 63,** the entry of the list `J7.pieces`. -/
theorem key_063 : PieceOK (pieceAt 63) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_063_to_5

end PriceKey
