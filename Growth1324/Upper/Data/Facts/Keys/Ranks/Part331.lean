import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part329
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part330

/-! Key piece 108 of 128, ranks 445061 to 446428. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_108_4 : joinScan keyJoint noMark 445061 [⟨0,86⟩] = some 525 := by
  rw [key_quick]
  decide +kernel

theorem key_108_5 : joinScan keyJoint noMark 445749 [⟨0,85⟩] = some 448 := by
  rw [key_quick]
  decide +kernel

theorem key_108_to_1 : joinScan keyJoint noMark 442333 [⟨0,171⟩] = some 945 :=
  (cut_octs 442333 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_108_0 key_108_1 rfl

theorem key_108_to_2 : joinScan keyJoint noMark 442333 [⟨0,256⟩] = some 1470 :=
  (cut_octs 442333 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_108_to_1 key_108_2 rfl

theorem key_108_to_3 : joinScan keyJoint noMark 442333 [⟨0,341⟩] = some 1988 :=
  (cut_octs 442333 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_108_to_2 key_108_3 rfl

theorem key_108_to_4 : joinScan keyJoint noMark 442333 [⟨0,427⟩] = some 2513 :=
  (cut_octs 442333 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_108_to_3 key_108_4 rfl

theorem key_108_to_5 : joinScan keyJoint noMark 442333 [⟨0,512⟩] = some 2961 :=
  (cut_octs 442333 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_108_to_4 key_108_5 rfl

/-- **Key piece 108,** the entry of the list `J7.pieces`. -/
theorem key_108 : PieceOK (pieceAt 108) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_108_to_5

end PriceKey
