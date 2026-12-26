import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part353
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part354

/-! Key piece 116 of 128, ranks 477555 to 479178. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_116_4 : joinScan keyJoint noMark 477555 [⟨0,101⟩] = some 630 := by
  rw [key_quick]
  decide +kernel

theorem key_116_5 : joinScan keyJoint noMark 478363 [⟨0,102⟩] = some 637 := by
  rw [key_quick]
  decide +kernel

theorem key_116_to_1 : joinScan keyJoint noMark 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,6⟩] = some 1143 :=
  (cut_octs 475086 [] 0 102 34 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,6⟩]).sum (by decide +kernel) (by decide +kernel)
    key_116_0 key_116_1 rfl

theorem key_116_to_2 : joinScan keyJoint noMark 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨63,0⟩] = some 1612 :=
  (cut_octs 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 6 62 [⟨63,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_116_to_1 key_116_2 rfl

theorem key_116_to_3 : joinScan keyJoint noMark 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,59⟩] = some 2003 :=
  (cut_ones 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 63 69 59 []).sum (by decide +kernel) (by decide +kernel)
    key_116_to_2 key_116_3 rfl

theorem key_116_to_4 : joinScan keyJoint noMark 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,160⟩] = some 2633 :=
  (cut_octs 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 59 101 []).sum (by decide +kernel) (by decide +kernel)
    key_116_to_3 key_116_4 rfl

theorem key_116_to_5 : joinScan keyJoint noMark 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,262⟩] = some 3270 :=
  (cut_octs 475086 [⟨0,136⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 160 102 []).sum (by decide +kernel) (by decide +kernel)
    key_116_to_4 key_116_5 rfl

/-- **Key piece 116,** the entry of the list `J7.pieces`. -/
theorem key_116 : PieceOK (pieceAt 116) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_116_to_5

end PriceKey
