import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part074
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part075

/-! Key piece 24 of 128, ranks 100985 to 102382. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_024_4 : joinScan keyJoint noMark 100985 [⟨134,37⟩] = some 393 := by
  rw [key_quick]
  decide +kernel

theorem key_024_5 : joinScan keyJoint noMark 101415 [⟨0,121⟩] = some 644 := by
  rw [key_quick]
  decide +kernel

theorem key_024_to_1 : joinScan keyJoint noMark 98290 [⟨0,242⟩] = some 1449 :=
  (cut_octs 98290 [] 0 121 121 []).sum (by decide +kernel) (by decide +kernel)
    key_024_0 key_024_1 rfl

theorem key_024_to_2 : joinScan keyJoint noMark 98290 [⟨0,300⟩,⟨101,0⟩] = some 1956 :=
  (cut_octs 98290 [] 0 242 58 [⟨101,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_024_to_1 key_024_2 rfl

theorem key_024_to_3 : joinScan keyJoint noMark 98290 [⟨0,300⟩,⟨295,0⟩] = some 2150 :=
  (cut_ones 98290 [⟨0,300⟩] 101 194 0 []).sum (by decide +kernel) (by decide +kernel)
    key_024_to_2 key_024_3 rfl

theorem key_024_to_4 : joinScan keyJoint noMark 98290 [⟨0,300⟩,⟨429,37⟩] = some 2543 :=
  (cut_ones 98290 [⟨0,300⟩] 295 134 37 []).sum (by decide +kernel) (by decide +kernel)
    key_024_to_3 key_024_4 rfl

theorem key_024_to_5 : joinScan keyJoint noMark 98290 [⟨0,300⟩,⟨429,158⟩] = some 3187 :=
  (cut_octs 98290 [⟨0,300⟩] 429 37 121 []).sum (by decide +kernel) (by decide +kernel)
    key_024_to_4 key_024_5 rfl

/-- **Key piece 24,** the entry of the list `J7.pieces`. -/
theorem key_024 : PieceOK (pieceAt 24) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_024_to_5

end PriceKey
