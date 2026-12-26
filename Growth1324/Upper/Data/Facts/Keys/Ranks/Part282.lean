import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part280
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part281

/-! Key piece 92 of 128, ranks 379453 to 380900. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_092_4 : joinScan keyJoint noMark 379453 [⟨0,90⟩] = some 546 := by
  rw [key_quick]
  decide +kernel

theorem key_092_5 : joinScan keyJoint noMark 380173 [⟨0,91⟩] = some 560 := by
  rw [key_quick]
  decide +kernel

theorem key_092_to_1 : joinScan keyJoint noMark 376811 [⟨66,140⟩] = some 906 :=
  (cut_octs 376811 [] 66 50 90 []).sum (by decide +kernel) (by decide +kernel)
    key_092_0 key_092_1 rfl

theorem key_092_to_2 : joinScan keyJoint noMark 376811 [⟨66,231⟩] = some 1368 :=
  (cut_octs 376811 [] 66 140 91 []).sum (by decide +kernel) (by decide +kernel)
    key_092_to_1 key_092_2 rfl

theorem key_092_to_3 : joinScan keyJoint noMark 376811 [⟨66,322⟩] = some 1830 :=
  (cut_octs 376811 [] 66 231 91 []).sum (by decide +kernel) (by decide +kernel)
    key_092_to_2 key_092_3 rfl

theorem key_092_to_4 : joinScan keyJoint noMark 376811 [⟨66,412⟩] = some 2376 :=
  (cut_octs 376811 [] 66 322 90 []).sum (by decide +kernel) (by decide +kernel)
    key_092_to_3 key_092_4 rfl

theorem key_092_to_5 : joinScan keyJoint noMark 376811 [⟨66,503⟩] = some 2936 :=
  (cut_octs 376811 [] 66 412 91 []).sum (by decide +kernel) (by decide +kernel)
    key_092_to_4 key_092_5 rfl

/-- **Key piece 92,** the entry of the list `J7.pieces`. -/
theorem key_092 : PieceOK (pieceAt 92) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_092_to_5

end PriceKey
