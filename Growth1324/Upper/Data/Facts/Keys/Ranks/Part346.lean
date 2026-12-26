import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part344
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part345

/-! Key piece 113 of 128, ranks 465966 to 466899. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_113_4 : joinScan keyJoint noMark 465966 [⟨0,17⟩,⟨42,59⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_113_5 : joinScan keyJoint noMark 466616 [⟨0,9⟩,⟨132,10⟩] = some 265 := by
  rw [key_quick]
  decide +kernel

theorem key_113_to_1 : joinScan keyJoint noMark 462807 [⟨0,203⟩] = some 1288 :=
  (cut_octs 462807 [] 0 102 101 []).sum (by decide +kernel) (by decide +kernel)
    key_113_0 key_113_1 rfl

theorem key_113_to_2 : joinScan keyJoint noMark 462807 [⟨0,305⟩] = some 2002 :=
  (cut_octs 462807 [] 0 203 102 []).sum (by decide +kernel) (by decide +kernel)
    key_113_to_1 key_113_2 rfl

theorem key_113_to_3 : joinScan keyJoint noMark 462807 [⟨0,388⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,0⟩] = some 2634 :=
  (cut_octs 462807 [] 0 305 83 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_113_to_2 key_113_3 rfl

theorem key_113_to_4 : joinScan keyJoint noMark 462807 [⟨0,388⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,59⟩] = some 3166 :=
  (cut_octs 462807 [⟨0,388⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩] 14 0 17 [⟨42,59⟩]).sum (by decide +kernel) (by decide +kernel)
    key_113_to_3 key_113_4 rfl

theorem key_113_to_5 : joinScan keyJoint noMark 462807 [⟨0,388⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,10⟩] = some 3431 :=
  (cut_octs 462807 [⟨0,388⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 59 9 [⟨132,10⟩]).sum (by decide +kernel) (by decide +kernel)
    key_113_to_4 key_113_5 rfl

/-- **Key piece 113,** the entry of the list `J7.pieces`. -/
theorem key_113 : PieceOK (pieceAt 113) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_113_to_5

end PriceKey
