import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part326
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part327

/-! Key piece 107 of 128, ranks 440512 to 442332. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_107_4 : joinScan keyJoint noMark 440512 [⟨29,103⟩] = some 645 := by
  rw [key_quick]
  decide +kernel

theorem key_107_5 : joinScan keyJoint noMark 441365 [⟨0,121⟩] = some 644 := by
  rw [key_quick]
  decide +kernel

theorem key_107_to_1 : joinScan keyJoint noMark 438240 [⟨0,234⟩,⟨13,0⟩] = some 1518 :=
  (cut_octs 438240 [] 0 121 113 [⟨13,0⟩]).sum (by decide +kernel) (by decide +kernel)
    key_107_0 key_107_1 rfl

theorem key_107_to_2 : joinScan keyJoint noMark 438240 [⟨0,234⟩,⟨206,0⟩] = some 1711 :=
  (cut_ones 438240 [⟨0,234⟩] 13 193 0 []).sum (by decide +kernel) (by decide +kernel)
    key_107_to_1 key_107_2 rfl

theorem key_107_to_3 : joinScan keyJoint noMark 438240 [⟨0,234⟩,⟨400,0⟩] = some 1905 :=
  (cut_ones 438240 [⟨0,234⟩] 206 194 0 []).sum (by decide +kernel) (by decide +kernel)
    key_107_to_2 key_107_3 rfl

theorem key_107_to_4 : joinScan keyJoint noMark 438240 [⟨0,234⟩,⟨429,103⟩] = some 2550 :=
  (cut_ones 438240 [⟨0,234⟩] 400 29 103 []).sum (by decide +kernel) (by decide +kernel)
    key_107_to_3 key_107_4 rfl

theorem key_107_to_5 : joinScan keyJoint noMark 438240 [⟨0,234⟩,⟨429,224⟩] = some 3194 :=
  (cut_octs 438240 [⟨0,234⟩] 429 103 121 []).sum (by decide +kernel) (by decide +kernel)
    key_107_to_4 key_107_5 rfl

/-- **Key piece 107,** the entry of the list `J7.pieces`. -/
theorem key_107 : PieceOK (pieceAt 107) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_107_to_5

end PriceKey
