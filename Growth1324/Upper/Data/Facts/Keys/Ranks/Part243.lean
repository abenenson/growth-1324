import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part241
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part242

/-! Key piece 79 of 128, ranks 326291 to 327658. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_079_4 : joinScan keyJoint noMark 326291 [⟨0,86⟩] = some 581 := by
  rw [key_quick]
  decide +kernel

theorem key_079_5 : joinScan keyJoint noMark 326979 [⟨0,85⟩] = some 497 := by
  rw [key_quick]
  decide +kernel

theorem key_079_to_1 : joinScan keyJoint noMark 323563 [⟨0,171⟩] = some 686 :=
  (cut_octs 323563 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_079_0 key_079_1 rfl

theorem key_079_to_2 : joinScan keyJoint noMark 323563 [⟨0,256⟩] = some 854 :=
  (cut_octs 323563 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_079_to_1 key_079_2 rfl

theorem key_079_to_3 : joinScan keyJoint noMark 323563 [⟨0,341⟩] = some 1372 :=
  (cut_octs 323563 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_079_to_2 key_079_3 rfl

theorem key_079_to_4 : joinScan keyJoint noMark 323563 [⟨0,427⟩] = some 1953 :=
  (cut_octs 323563 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_079_to_3 key_079_4 rfl

theorem key_079_to_5 : joinScan keyJoint noMark 323563 [⟨0,512⟩] = some 2450 :=
  (cut_octs 323563 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_079_to_4 key_079_5 rfl

/-- **Key piece 79,** the entry of the list `J7.pieces`. -/
theorem key_079 : PieceOK (pieceAt 79) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_079_to_5

end PriceKey
