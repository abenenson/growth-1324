import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part154
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part155

/-! Key piece 50 of 128, ranks 207507 to 208874. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_050_4 : joinScan keyJoint noMark 207507 [⟨0,86⟩] = some 532 := by
  rw [key_quick]
  decide +kernel

theorem key_050_5 : joinScan keyJoint noMark 208195 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_050_to_1 : joinScan keyJoint noMark 204779 [⟨0,171⟩] = some 952 :=
  (cut_octs 204779 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_050_0 key_050_1 rfl

theorem key_050_to_2 : joinScan keyJoint noMark 204779 [⟨0,256⟩] = some 1421 :=
  (cut_octs 204779 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_050_to_1 key_050_2 rfl

theorem key_050_to_3 : joinScan keyJoint noMark 204779 [⟨0,341⟩] = some 1939 :=
  (cut_octs 204779 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_050_to_2 key_050_3 rfl

theorem key_050_to_4 : joinScan keyJoint noMark 204779 [⟨0,427⟩] = some 2471 :=
  (cut_octs 204779 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_050_to_3 key_050_4 rfl

theorem key_050_to_5 : joinScan keyJoint noMark 204779 [⟨0,512⟩] = some 2891 :=
  (cut_octs 204779 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_050_to_4 key_050_5 rfl

/-- **Key piece 50,** the entry of the list `J7.pieces`. -/
theorem key_050 : PieceOK (pieceAt 50) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_050_to_5

end PriceKey
