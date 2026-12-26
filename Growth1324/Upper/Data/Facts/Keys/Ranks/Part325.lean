import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part322
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part323
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part324

/-! Key piece 106 of 128, ranks 437140 to 438239. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_106_4 : joinScan keyJoint noMark 437140 [⟨0,41⟩,⟨97,0⟩] = some 370 := by
  rw [key_quick]
  decide +kernel

theorem key_106_5 : joinScan keyJoint noMark 437565 [⟨35,80⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_106_to_1 : joinScan keyJoint noMark 434147 [⟨0,203⟩] = some 1421 :=
  (cut_octs 434147 [] 0 102 101 []).sum (by decide +kernel) (by decide +kernel)
    key_106_0 key_106_1 rfl

theorem key_106_to_2 : joinScan keyJoint noMark 434147 [⟨0,305⟩] = some 2135 :=
  (cut_octs 434147 [] 0 203 102 []).sum (by decide +kernel) (by decide +kernel)
    key_106_to_1 key_106_2 rfl

theorem key_106_to_3 : joinScan keyJoint noMark 434147 [⟨0,318⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,27⟩] = some 2599 :=
  (cut_octs 434147 [] 0 305 13 [⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,27⟩]).sum (by decide +kernel) (by decide +kernel)
    key_106_to_2 key_106_3 rfl

theorem key_106_to_4 : joinScan keyJoint noMark 434147 [⟨0,318⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨97,0⟩] = some 2969 :=
  (cut_octs 434147 [⟨0,318⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩] 42 27 41 [⟨97,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_106_to_3 key_106_4 rfl

theorem key_106_to_5 : joinScan keyJoint noMark 434147 [⟨0,318⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩,⟨132,80⟩] = some 3452 :=
  (cut_ones 434147 [⟨0,318⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨5,3⟩,⟨14,17⟩,⟨42,68⟩] 97 35 80 []).sum (by decide +kernel) (by decide +kernel)
    key_106_to_4 key_106_5 rfl

/-- **Key piece 106,** the entry of the list `J7.pieces`. -/
theorem key_106 : PieceOK (pieceAt 106) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_106_to_5

end PriceKey
