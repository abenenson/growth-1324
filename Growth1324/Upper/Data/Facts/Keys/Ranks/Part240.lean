import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part238
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part239

/-! Key piece 78 of 128, ranks 322195 to 323562. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_078_4 : joinScan keyJoint noMark 322195 [⟨0,86⟩] = some 504 := by
  rw [key_quick]
  decide +kernel

theorem key_078_5 : joinScan keyJoint noMark 322883 [⟨0,85⟩] = some 553 := by
  rw [key_quick]
  decide +kernel

theorem key_078_to_1 : joinScan keyJoint noMark 319467 [⟨0,171⟩] = some 1036 :=
  (cut_octs 319467 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_078_0 key_078_1 rfl

theorem key_078_to_2 : joinScan keyJoint noMark 319467 [⟨0,256⟩] = some 1631 :=
  (cut_octs 319467 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_078_to_1 key_078_2 rfl

theorem key_078_to_3 : joinScan keyJoint noMark 319467 [⟨0,341⟩] = some 2226 :=
  (cut_octs 319467 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_078_to_2 key_078_3 rfl

theorem key_078_to_4 : joinScan keyJoint noMark 319467 [⟨0,427⟩] = some 2730 :=
  (cut_octs 319467 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_078_to_3 key_078_4 rfl

theorem key_078_to_5 : joinScan keyJoint noMark 319467 [⟨0,512⟩] = some 3283 :=
  (cut_octs 319467 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_078_to_4 key_078_5 rfl

/-- **Key piece 78,** the entry of the list `J7.pieces`. -/
theorem key_078 : PieceOK (pieceAt 78) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_078_to_5

end PriceKey
