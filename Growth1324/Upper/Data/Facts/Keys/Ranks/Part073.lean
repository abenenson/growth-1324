import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part071
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part072

/-! Key piece 23 of 128, ranks 97356 to 98289. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_023_4 : joinScan keyJoint noMark 97356 [⟨0,13⟩,⟨42,63⟩] = some 539 := by
  rw [key_quick]
  decide +kernel

theorem key_023_5 : joinScan keyJoint noMark 98006 [⟨0,5⟩,⟨132,14⟩] = some 265 := by
  rw [key_quick]
  decide +kernel

theorem key_023_to_1 : joinScan keyJoint noMark 94197 [⟨0,203⟩] = some 1421 :=
  (cut_octs 94197 [] 0 102 101 []).sum (by decide +kernel) (by decide +kernel)
    key_023_0 key_023_1 rfl

theorem key_023_to_2 : joinScan keyJoint noMark 94197 [⟨0,305⟩] = some 2135 :=
  (cut_octs 94197 [] 0 203 102 []).sum (by decide +kernel) (by decide +kernel)
    key_023_to_1 key_023_2 rfl

theorem key_023_to_3 : joinScan keyJoint noMark 94197 [⟨0,384⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,4⟩] = some 2760 :=
  (cut_octs 94197 [] 0 305 79 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,4⟩]).sum (by decide +kernel) (by decide +kernel)
    key_023_to_2 key_023_3 rfl

theorem key_023_to_4 : joinScan keyJoint noMark 94197 [⟨0,384⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,63⟩] = some 3299 :=
  (cut_octs 94197 [⟨0,384⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩] 14 4 13 [⟨42,63⟩]).sum (by decide +kernel) (by decide +kernel)
    key_023_to_3 key_023_4 rfl

theorem key_023_to_5 : joinScan keyJoint noMark 94197 [⟨0,384⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,14⟩] = some 3564 :=
  (cut_octs 94197 [⟨0,384⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 63 5 [⟨132,14⟩]).sum (by decide +kernel) (by decide +kernel)
    key_023_to_4 key_023_5 rfl

/-- **Key piece 23,** the entry of the list `J7.pieces`. -/
theorem key_023 : PieceOK (pieceAt 23) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_023_to_5

end PriceKey
