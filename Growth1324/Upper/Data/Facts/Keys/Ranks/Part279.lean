import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part277
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part278

/-! Key piece 91 of 128, ranks 376152 to 376810. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_091_4 : joinScan keyJoint noMark 376152 [⟨0,37⟩,⟨152,0⟩] = some 411 := by
  rw [key_quick]
  decide +kernel

theorem key_091_5 : joinScan keyJoint noMark 376600 [⟨211,0⟩] = some 211 := by
  rw [key_quick]
  decide +kernel

theorem key_091_to_1 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,13⟩] = some 1142 :=
  (cut_octs 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 31 37 [⟨132,13⟩]).sum (by decide +kernel) (by decide +kernel)
    key_091_0 key_091_1 rfl

theorem key_091_to_2 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,145⟩] = some 1898 :=
  (cut_octs 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 13 132 []).sum (by decide +kernel) (by decide +kernel)
    key_091_to_1 key_091_2 rfl

theorem key_091_to_3 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,277⟩] = some 2745 :=
  (cut_octs 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 145 132 []).sum (by decide +kernel) (by decide +kernel)
    key_091_to_2 key_091_3 rfl

theorem key_091_to_4 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,314⟩,⟨152,0⟩] = some 3156 :=
  (cut_octs 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 277 37 [⟨152,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_091_to_3 key_091_4 rfl

theorem key_091_to_5 : joinScan keyJoint noMark 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,314⟩,⟨363,0⟩] = some 3367 :=
  (cut_ones 372715 [⟨0,39⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,314⟩] 152 211 0 []).sum (by decide +kernel) (by decide +kernel)
    key_091_to_4 key_091_5 rfl

/-- **Key piece 91,** the entry of the list `J7.pieces`. -/
theorem key_091 : PieceOK (pieceAt 91) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_091_to_5

end PriceKey
