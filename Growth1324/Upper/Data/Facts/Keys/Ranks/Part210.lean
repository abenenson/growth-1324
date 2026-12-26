import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part208
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part209

/-! Key piece 68 of 128, ranks 281235 to 282602. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_068_4 : joinScan keyJoint noMark 281235 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_068_5 : joinScan keyJoint noMark 281923 [⟨0,85⟩] = some 329 := by
  rw [key_quick]
  decide +kernel

theorem key_068_to_1 : joinScan keyJoint noMark 278507 [⟨0,171⟩] = some 1043 :=
  (cut_octs 278507 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_068_0 key_068_1 rfl

theorem key_068_to_2 : joinScan keyJoint noMark 278507 [⟨0,256⟩] = some 1372 :=
  (cut_octs 278507 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_068_to_1 key_068_2 rfl

theorem key_068_to_3 : joinScan keyJoint noMark 278507 [⟨0,341⟩] = some 1890 :=
  (cut_octs 278507 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_068_to_2 key_068_3 rfl

theorem key_068_to_4 : joinScan keyJoint noMark 278507 [⟨0,427⟩] = some 2415 :=
  (cut_octs 278507 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_068_to_3 key_068_4 rfl

theorem key_068_to_5 : joinScan keyJoint noMark 278507 [⟨0,512⟩] = some 2744 :=
  (cut_octs 278507 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_068_to_4 key_068_5 rfl

/-- **Key piece 68,** the entry of the list `J7.pieces`. -/
theorem key_068 : PieceOK (pieceAt 68) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_068_to_5

end PriceKey
