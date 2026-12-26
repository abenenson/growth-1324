import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part350
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part351

/-! Key piece 115 of 128, ranks 473621 to 475085. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_115_4 : joinScan keyJoint noMark 473621 [⟨41,76⟩] = some 468 := by
  rw [key_quick]
  decide +kernel

theorem key_115_5 : joinScan keyJoint noMark 474270 [⟨0,102⟩] = some 623 := by
  rw [key_quick]
  decide +kernel

theorem key_115_to_1 : joinScan keyJoint noMark 470993 [⟨0,203⟩] = some 1295 :=
  (cut_octs 470993 [] 0 102 101 []).sum (by decide +kernel) (by decide +kernel)
    key_115_0 key_115_1 rfl

theorem key_115_to_2 : joinScan keyJoint noMark 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,23⟩] = some 1759 :=
  (cut_octs 470993 [] 0 203 17 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,23⟩]).sum (by decide +kernel) (by decide +kernel)
    key_115_to_1 key_115_2 rfl

theorem key_115_to_3 : joinScan keyJoint noMark 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨91,0⟩] = some 2151 :=
  (cut_octs 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 23 45 [⟨91,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_115_to_2 key_115_3 rfl

theorem key_115_to_4 : joinScan keyJoint noMark 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,76⟩] = some 2619 :=
  (cut_ones 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 91 41 76 []).sum (by decide +kernel) (by decide +kernel)
    key_115_to_3 key_115_4 rfl

theorem key_115_to_5 : joinScan keyJoint noMark 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,178⟩] = some 3242 :=
  (cut_octs 470993 [⟨0,220⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 132 76 102 []).sum (by decide +kernel) (by decide +kernel)
    key_115_to_4 key_115_5 rfl

/-- **Key piece 115,** the entry of the list `J7.pieces`. -/
theorem key_115 : PieceOK (pieceAt 115) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_115_to_5

end PriceKey
