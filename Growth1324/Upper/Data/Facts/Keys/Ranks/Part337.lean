import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part335
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part336

/-! Key piece 110 of 128, ranks 452994 to 454617. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_110_4 : joinScan keyJoint noMark 452994 [⟨0,101⟩] = some 623 := by
  rw [key_quick]
  decide +kernel

theorem key_110_5 : joinScan keyJoint noMark 453802 [⟨0,102⟩] = some 679 := by
  rw [key_quick]
  decide +kernel

theorem key_110_to_1 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,45⟩] = some 1164 :=
  (cut_ones 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩] 2 3 3 [⟨14,17⟩,⟨42,45⟩]).sum (by decide +kernel) (by decide +kernel)
    key_110_0 key_110_1 rfl

theorem key_110_to_2 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨126,0⟩] = some 1451 :=
  (cut_octs 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 45 23 [⟨126,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_110_to_1 key_110_2 rfl

theorem key_110_to_3 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,98⟩] = some 2017 :=
  (cut_ones 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 126 6 98 []).sum (by decide +kernel) (by decide +kernel)
    key_110_to_2 key_110_3 rfl

theorem key_110_to_4 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,199⟩] = some 2640 :=
  (cut_octs 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 98 101 []).sum (by decide +kernel) (by decide +kernel)
    key_110_to_3 key_110_4 rfl

theorem key_110_to_5 : joinScan keyJoint noMark 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,301⟩] = some 3319 :=
  (cut_octs 450525 [⟨0,97⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 199 102 []).sum (by decide +kernel) (by decide +kernel)
    key_110_to_4 key_110_5 rfl

/-- **Key piece 110,** the entry of the list `J7.pieces`. -/
theorem key_110 : PieceOK (pieceAt 110) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_110_to_5

end PriceKey
