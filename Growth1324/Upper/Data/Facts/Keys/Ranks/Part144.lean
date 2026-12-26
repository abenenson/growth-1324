import Growth1324.Upper.Check.Keys.Production.Store.JoinedStore
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part142
import Growth1324.Upper.Data.Facts.Keys.Ranks.Part143

/-! Key piece 46 of 128, ranks 191123 to 192490. -/
namespace PriceKey
open Graph.Binding.KeyPack

theorem key_046_4 : joinScan keyJoint noMark 191123 [⟨0,86⟩] = some 483 := by
  rw [key_quick]
  decide +kernel

theorem key_046_5 : joinScan keyJoint noMark 191811 [⟨0,85⟩] = some 420 := by
  rw [key_quick]
  decide +kernel

theorem key_046_to_1 : joinScan keyJoint noMark 188395 [⟨0,171⟩] = some 322 :=
  (cut_octs 188395 [] 0 85 86 []).sum (by decide +kernel) (by decide +kernel)
    key_046_0 key_046_1 rfl

theorem key_046_to_2 : joinScan keyJoint noMark 188395 [⟨0,256⟩] = some 686 :=
  (cut_octs 188395 [] 0 171 85 []).sum (by decide +kernel) (by decide +kernel)
    key_046_to_1 key_046_2 rfl

theorem key_046_to_3 : joinScan keyJoint noMark 188395 [⟨0,341⟩] = some 1155 :=
  (cut_octs 188395 [] 0 256 85 []).sum (by decide +kernel) (by decide +kernel)
    key_046_to_2 key_046_3 rfl

theorem key_046_to_4 : joinScan keyJoint noMark 188395 [⟨0,427⟩] = some 1638 :=
  (cut_octs 188395 [] 0 341 86 []).sum (by decide +kernel) (by decide +kernel)
    key_046_to_3 key_046_4 rfl

theorem key_046_to_5 : joinScan keyJoint noMark 188395 [⟨0,512⟩] = some 2058 :=
  (cut_octs 188395 [] 0 427 85 []).sum (by decide +kernel) (by decide +kernel)
    key_046_to_4 key_046_5 rfl

/-- **Key piece 46,** the entry of the list `J7.pieces`. -/
theorem key_046 : PieceOK (pieceAt 46) :=
  piece_same (by decide +kernel) (by decide +kernel) (by decide +kernel) key_046_to_5

end PriceKey
