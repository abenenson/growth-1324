import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part181
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part182

/-! Key piece 59 of 128, ranks 244371 to 245738. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_059_4 : joinScan keyJoint noMark 244371 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_059_5 : joinScan keyJoint noMark 245059 [⟨0,85⟩] = some 518 := by
  rw [key_quick]
  decide +kernel

theorem key_059_to_1 : joinScan keyJoint noMark 241643 [⟨0,171⟩] = some 1050 :=
  (cut_octs 241643 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_059_0 key_059_1 rfl

theorem key_059_to_2 : joinScan keyJoint noMark 241643 [⟨0,256⟩] = some 1568 :=
  (cut_octs 241643 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_059_to_1 key_059_2 rfl

theorem key_059_to_3 : joinScan keyJoint noMark 241643 [⟨0,341⟩] = some 2086 :=
  (cut_octs 241643 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_059_to_2 key_059_3 rfl

theorem key_059_to_4 : joinScan keyJoint noMark 241643 [⟨0,427⟩] = some 2618 :=
  (cut_octs 241643 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_059_to_3 key_059_4 rfl

theorem key_059_to_5 : joinScan keyJoint noMark 241643 [⟨0,512⟩] = some 3136 :=
  (cut_octs 241643 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_059_to_4 key_059_5 rfl

/-- **Key piece 59,** the entry of the list `J7.pieces`. -/
theorem key_059 : PieceOK (pieceAt 59) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_059_to_5

end PriceKey
