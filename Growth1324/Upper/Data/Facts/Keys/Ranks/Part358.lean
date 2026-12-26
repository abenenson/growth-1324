import Growth1324.Upper.Check.Keys.Production.Scans.LabelNumbers
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part356
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part357

/-! Key piece 117 of 128, ranks 481816 to 483272. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_117_4 : joinScan keyJoint noMark 481816 [⟨0,107⟩] = some 686 := by
  rw [key_quick]
  decide +kernel

theorem key_117_5 : joinScan keyJoint noMark 482672 [⟨0,43⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,3⟩] = some 527 := by
  rw [key_quick,scan_quick]
  decide +kernel

theorem key_117_to_1 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨52,0⟩] = some 1062 :=
  (cut_ones 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 32 10 68 [⟨52,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_117_0 key_117_1 rfl

theorem key_117_to_2 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,57⟩] = some 1450 :=
  (cut_ones 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 52 80 57 []).sum (by decide +kernel) (by decide +kernel)
    key_117_to_1 key_117_2 rfl

theorem key_117_to_3 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,164⟩] = some 2108 :=
  (cut_octs 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 57 107 []).sum (by decide +kernel) (by decide +kernel)
    key_117_to_2 key_117_3 rfl

theorem key_117_to_4 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,271⟩] = some 2794 :=
  (cut_octs 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 164 107 []).sum (by decide +kernel) (by decide +kernel)
    key_117_to_3 key_117_4 rfl

theorem key_117_to_5 : joinScan keyJoint noMark 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,314⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,3⟩] = some 3321 :=
  (cut_octs 479179 [⟨0,52⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 271 43 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,3⟩]).sum (by decide +kernel) (by decide +kernel)
    key_117_to_4 key_117_5 rfl

/-- **Key piece 117,** the entry of the list `J7.pieces`. -/
theorem key_117 : PieceOK (pieceAt 117) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_117_to_5

end PriceKey
