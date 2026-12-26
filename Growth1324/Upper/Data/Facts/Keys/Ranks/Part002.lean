import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part000
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part001

/-! Key piece 0 of 128, ranks 1897 to 4088. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_000_4 : joinScan keyJoint noMark 1897 [⟨0,137⟩] = some 791 := by
  rw [key_quick]
  decide +kernel

theorem key_000_5 : joinScan keyJoint noMark 2993 [⟨0,137⟩] = some 868 := by
  rw [key_quick]
  decide +kernel

theorem key_000_to_1 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨47,0⟩] = some 1055 :=
  (cut_ones 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩] 113 19 96 [⟨47,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_000_0 key_000_1 rfl

theorem key_000_to_2 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨266,0⟩] = some 1274 :=
  (cut_ones 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩] 47 219 0 []).sum (by decide +kernel) (by decide +kernel)
    key_000_to_1 key_000_2 rfl

theorem key_000_to_3 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨429,36⟩] = some 1689 :=
  (cut_ones 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩] 266 163 36 []).sum (by decide +kernel) (by decide +kernel)
    key_000_to_2 key_000_3 rfl

theorem key_000_to_4 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨429,173⟩] = some 2480 :=
  (cut_octs 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩] 429 36 137 []).sum (by decide +kernel) (by decide +kernel)
    key_000_to_3 key_000_4 rfl

theorem key_000_to_5 : joinScan keyJoint noMark 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩,⟨429,310⟩] = some 3348 :=
  (cut_octs 0 [⟨1,0⟩,⟨2,0⟩,⟨5,1⟩,⟨14,4⟩,⟨42,22⟩,⟨132,96⟩] 429 173 137 []).sum (by decide +kernel) (by decide +kernel)
    key_000_to_4 key_000_5 rfl

/-- **Key piece 0,** the entry of the list `J7.pieces`. -/
theorem key_000 : PieceOK (pieceAt 0) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_000_to_5

end PriceKey
