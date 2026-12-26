import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part347
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part348

/-! Key piece 114 of 128, ranks 469893 to 470992. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_114_4 : joinScan keyJoint noMark 469893 [⟨0,27⟩,⟨120,0⟩] = some 309 := by
  rw [key_quick]
  decide +kernel

theorem key_114_5 : joinScan keyJoint noMark 470229 [⟨12,94⟩] = some 551 := by
  rw [key_quick]
  decide +kernel

theorem key_114_to_1 : joinScan keyJoint noMark 466900 [⟨0,203⟩] = some 1211 :=
  (cut_octs 466900 [] 0 102 101 []).sum (by decide +kernel) (by decide +kernel)
    key_114_0 key_114_1 rfl

theorem key_114_to_2 : joinScan keyJoint noMark 466900 [⟨0,304⟩,⟨1,0⟩] = some 1884 :=
  (cut_octs 466900 [] 0 203 101 [⟨1,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_114_to_1 key_114_2 rfl

theorem key_114_to_3 : joinScan keyJoint noMark 466900 [⟨0,304⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,41⟩] = some 2340 :=
  (cut_append 466900 [⟨0,304⟩,⟨1,0⟩] [⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,41⟩]).sum (by decide +kernel) (by decide +kernel)
    key_114_to_2 key_114_3 rfl

theorem key_114_to_4 : joinScan keyJoint noMark 466900 [⟨0,304⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨120,0⟩] = some 2649 :=
  (cut_octs 466900 [⟨0,304⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 41 27 [⟨120,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_114_to_3 key_114_4 rfl

theorem key_114_to_5 : joinScan keyJoint noMark 466900 [⟨0,304⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,94⟩] = some 3200 :=
  (cut_ones 466900 [⟨0,304⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 120 12 94 []).sum (by decide +kernel) (by decide +kernel)
    key_114_to_4 key_114_5 rfl

/-- **Key piece 114,** the entry of the list `J7.pieces`. -/
theorem key_114 : PieceOK (pieceAt 114) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_114_to_5

end PriceKey
